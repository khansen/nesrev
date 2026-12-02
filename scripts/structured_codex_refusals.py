"""Correlate disabled-tool refusals; this never authorizes tool execution."""
from datetime import datetime
import hashlib
import json
import math
import time

MAX_REFUSALS = 2
REFUSAL_SECONDS = 5
HOST_REFUSAL = 'code-mode host is disabled'
INPUT_TOOLS = frozenset(('request_user_input', 'request_user_input_async'))
PROMPT = ('\nOnly mcp__facts__operation works in this session. The offered functions.exec, '
          'functions.wait, functions.request_user_input and functions.request_user_input_async '
          'tools are disabled; call the facts tool directly. If a disabled-tool call '
          'is refused, correct the mistake by using facts.\n')


def offered_policy():
    return {'schema':'disabled-tool-recovery-v1', 'per_invocation':MAX_REFUSALS,
            'refusal_seconds':REFUSAL_SECONDS,
            'tools':{'mcp__facts__operation':'Allowed through the facts hook and service contract.',
                'functions__exec':'Correctable only with the exact disabled-host refusal.',
                'functions__wait':'Correctable only with the exact disabled-host refusal.',
                **{'functions__'+name:'Correctable only with a matching hook deny; any native output must be the exact blocked output.'
                   for name in sorted(INPUT_TOOLS)}},
            'terminal':'Unknown tool, declaration/configuration drift, any other output, missing or overdue evidence, or more than two attempts.'}


def require(ok):
    if not ok:
        raise ValueError('CODEX_FORBIDDEN_SESSION_CALL')


def stamp(item):
    value = item.get('internal_chat_message_metadata_passthrough', {})
    turn = value.get('turn_id')
    require(isinstance(turn, str) and bool(turn))
    # create_time starts with streamed arguments; the outer line records the
    # completed item. Only session_items supplies this field, never the payload.
    try:
        written = datetime.fromisoformat(item['_rollout_timestamp'])
        require(written.tzinfo is not None)
        at = written.timestamp()
    except (KeyError, TypeError, ValueError, OverflowError):
        raise ValueError('CODEX_FORBIDDEN_SESSION_CALL') from None
    require(math.isfinite(at) and at > 0)
    return turn, at


def hook_shape(row):
    return (row.get('decision') == 'deny' and row.get('tool') in INPUT_TOOLS
            and all(isinstance(row.get(k), str) and row[k]
                    for k in ('tool_use_id', 'session_id', 'input_sha256'))
            and type(row.get('at')) in (int, float) and math.isfinite(row['at']))


def assess(items, calls, hooks, thread):
    """Return correlated refusals and incomplete pairs, retaining original calls.

    Metadata is from the pinned client's private rollout, not model arguments.
    Compaction replacement history is not new delivery or a new allowance.
    """
    raw = {}; outputs = {}; positions = {}; counts = {}; recovered = []; pending = []
    for position, item in enumerate(items):
        kind = item.get('type')
        if kind in ('function_call', 'custom_tool_call'):
            key = item.get('call_id')
            require(key not in raw)
            raw[key] = item
            positions[key] = position
        elif kind in ('function_call_output', 'custom_tool_call_output'):
            outputs.setdefault(item.get('call_id'), []).append((position,item))
    denied = [r for r in hooks if r.get('decision') == 'deny']
    for row in denied:
        require(hook_shape(row) and row['session_id'] == thread)
        if row['tool_use_id'] not in raw:
            pending.append({'call_id': row['tool_use_id'], 'at': row['at']})
    for call in calls:
        if call['allowed']:
            require(not any(r['tool_use_id'] == call.get('call_id') for r in denied))
            continue
        key = call.get('call_id'); item = raw.get(key)
        require(isinstance(key, str) and key and item is not None
                and call['namespace'] == 'functions'
                and call['tool'] in INPUT_TOOLS | {'exec', 'wait'})
        turn, at = stamp(item)
        counts[turn] = counts.get(turn, 0) + 1
        require(counts[turn] <= MAX_REFUSALS)
        answer = outputs.get(key, [])
        require(len(answer) <= 1)
        rows = [r for r in denied if r['tool_use_id'] == key]
        expected = HOST_REFUSAL
        if call['tool'] in INPUT_TOOLS:
            expected = 'Tool call blocked by PreToolUse hook: STRUCTURED_PASS_DENY. Tool: ' + call['tool']
            require(len(rows) <= 1)
            if rows:
                args = json.loads(item['arguments'])
                digest = hashlib.sha256(json.dumps(args, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
                require(rows[0]['tool'] == call['tool'] and rows[0]['input_sha256'] == digest
                        and 0 <= rows[0]['at'] - at <= REFUSAL_SECONDS)
        else:
            require(not rows)
        if answer:
            out_position, output = answer[0]; out_turn, finished = stamp(output)
            require(out_position > positions[key])
            require(output.get('type') == ('custom_tool_call_output' if call['tool'] == 'exec'
                                          else 'function_call_output')
                    and output.get('output') == expected and out_turn == turn
                    and 0 <= finished - at <= REFUSAL_SECONDS)
        if (call['tool'] in INPUT_TOOLS and not rows) or (call['tool'] not in INPUT_TOOLS and not answer):
            pending.append({'call_id': key, 'at': at})
        else:
            finished = finished if answer else rows[0]['at']
            recovered.append({'call_id': key, 'tool': call['name'], 'turn_id': turn,
                              'started': at, 'refused': finished, 'error_class': 'correctable',
                              'evidence': 'hook-deny' if rows else 'native-host-refusal'})
    return {'recoveries': recovered, 'pending': pending}


class Guard:
    """Bound observation lag and the aggregate allowance of one invocation."""
    def __init__(self, configuration_check, previous=()):
        self.configuration_check = configuration_check
        self.previous = set(previous)
        self.checked = set(previous)
        self.check_intervals = []
        self.waiting = {}

    def check(self, result, *, final=False, now=None):
        now = time.time() if now is None else now
        rows = result['recoveries'] + result['pending']
        require(len({r['call_id'] for r in rows} - self.previous) <= MAX_REFUSALS)
        for row in result['pending']:
            # Completed proof uses native timestamps in assess(). While proof
            # is missing, exclude only time spent in our own verification.
            at = min(row['at'], self.waiting.get(row['call_id'], row['at']))
            self.waiting[row['call_id']] = at
            paused = sum(max(0, min(now, end) - max(at, start))
                         for start, end in self.check_intervals)
            require(not final and now >= row['at'] and now - at - paused <= REFUSAL_SECONDS)
        identities = {r['call_id'] for r in rows}
        if rows and (final or identities - self.checked):
            require(self.configuration_check is not None)
            started = time.time()
            self.configuration_check()
            self.check_intervals.append((started, time.time()))
            self.checked.update(identities)
        for row in result['recoveries']:
            self.waiting.pop(row['call_id'], None)
        return not result['pending']
