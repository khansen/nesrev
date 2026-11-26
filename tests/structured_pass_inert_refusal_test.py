"""Disabled native calls recover only with correlated, timely refusal evidence."""
import copy
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
import time
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import structured_codex_client as client
import structured_codex_refusals as inert
import structured_pass_codex_client_test as fixtures

DECLARATION = fixtures.DECLARATION
OBSERVED = json.loads((Path(__file__).parent/'fixtures/codex_inert_discovery.json').read_text())


def timestamp(at):
    return datetime.fromtimestamp(at, timezone.utc).isoformat()


def event(item):
    payload=copy.deepcopy(item)
    at=payload.pop('_rollout_timestamp',None)
    return {'type':'response_item','timestamp':at,'payload':payload}


def pair(tool='exec', ident='disabled', at=100, turn='turn'):
    call = copy.deepcopy(OBSERVED['call']); output = copy.deepcopy(OBSERVED['output'])
    for item, when in ((call, at), (output, at+.32)):
        item['call_id'] = ident
        item['internal_chat_message_metadata_passthrough'] = {'turn_id':turn,'create_time':when}
        item['_rollout_timestamp'] = timestamp(when)
    call['name'] = tool
    if tool != 'exec':
        call['type']='function_call'; call.pop('input'); call['arguments']='{}'
        output['type']='function_call_output'
    if tool in inert.INPUT_TOOLS:
        output['output']='Tool call blocked by PreToolUse hook: STRUCTURED_PASS_DENY. Tool: '+tool
    return call, output


def items(*parts):
    return [{'type':'additional_tools','tools':DECLARATION},*parts]


def hook(tool, ident='disabled', at=100.3):
    return {'tool':tool,'tool_use_id':ident,'session_id':'thread',
            'input_sha256':hashlib.sha256(b'{}').hexdigest(),'at':at,'decision':'deny'}


def assess(rows, hooks=()):
    return inert.assess(rows, client.session_calls(rows, require_declaration=True), hooks, 'thread')


class CompletionTimingTests(unittest.TestCase):
    def setUp(self):
        self.tmp=tempfile.TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.home=Path(self.tmp.name);(self.home/'sessions').mkdir()
        self.path=self.home/'sessions/rollout-timing.jsonl'

    def load(self,parts):
        rows=[{'type':'session_meta','payload':{'id':'thread'}},*(event(i) for i in items(*parts))]
        self.path.write_text(''.join(json.dumps(row)+'\n' for row in rows))
        return client.session_items(self.home,'thread',pending=True)[1]

    def long_call(self,tool):
        call,output=pair(tool)
        # A retained 912-character call streamed for 6.48 s; round up to 6.5 s.
        call['internal_chat_message_metadata_passthrough']['create_time']=93.5
        if tool=='exec':call['input']='#'+'x'*911
        output['internal_chat_message_metadata_passthrough']['create_time']=100.015
        output['_rollout_timestamp']=timestamp(100.015)
        return call,output

    def test_long_stream_recovers_together_and_call_first_for_all_disabled_tools(self):
        for tool in ('exec','wait',*sorted(inert.INPUT_TOOLS)):
            for call_first in (False,True):
                with self.subTest(tool=tool,call_first=call_first):
                    call,output=self.long_call(tool);guard=inert.Guard(Mock())
                    if call_first:
                        pending=assess(self.load([call]))
                        self.assertFalse(guard.check(pending,now=100.001))
                        self.assertEqual(pending['pending'][0]['at'],100)
                    hooks=[hook(tool,at=100.01)] if tool in inert.INPUT_TOOLS else []
                    proof=assess(self.load([call,output]),hooks)
                    self.assertTrue(guard.check(proof,final=True,now=100.02))
                    self.assertEqual(proof['recoveries'][0]['started'],100)
                    self.assertAlmostEqual(proof['recoveries'][0]['refused']-100,.015)

    def test_late_output_hook_or_missing_proof_still_refuses(self):
        for tool in ('exec','wait',*sorted(inert.INPUT_TOOLS)):
            call,output=self.long_call(tool)
            hooks=[hook(tool,at=100.01)] if tool in inert.INPUT_TOOLS else []
            for at in (99.999,105.001):
                output['_rollout_timestamp']=timestamp(at)
                with self.subTest(tool=tool,output_at=at),self.assertRaises(ValueError):
                    assess(self.load([call,output]),hooks)
            with self.subTest(tool=tool,pending=True),self.assertRaises(ValueError):
                inert.Guard(Mock()).check(assess(self.load([call])),now=105.001)
            if tool in inert.INPUT_TOOLS:
                for at in (99.999,105.001):
                    with self.subTest(tool=tool,hook_at=at),self.assertRaises(ValueError):
                        assess(self.load([call]),[hook(tool,at=at)])

    def test_missing_malformed_or_payload_supplied_line_time_cannot_recover(self):
        call,output=pair()
        for value in (None,False,100,'bad','1970-01-01T00:01:40','1970-01-01T00:00:00+00:00'):
            with self.subTest(value=value),self.assertRaises(ValueError):
                assess(self.load([{**call,'_rollout_timestamp':value},output]))
        self.load([call,output])
        rows=[json.loads(line) for line in self.path.read_text().splitlines()]
        rows[2]['payload']['_rollout_timestamp']=timestamp(100)
        self.path.write_text(''.join(json.dumps(row)+'\n' for row in rows))
        with self.assertRaises(ValueError):client.session_items(self.home,'thread')


class RefusalTests(unittest.TestCase):
    def test_observed_discovery_and_all_offered_routes(self):
        rows=items({**OBSERVED['call'],'_rollout_timestamp':OBSERVED['call_timestamp']},
                   {**OBSERVED['output'],'_rollout_timestamp':OBSERVED['output_timestamp']})
        result=assess(rows)
        self.assertEqual(result['pending'],[])
        self.assertEqual(result['recoveries'][0]['error_class'],'correctable')
        for tool in ('exec','wait',*sorted(inert.INPUT_TOOLS)):
            with self.subTest(tool=tool):
                rows=items(*pair(tool)); hooks=[hook(tool)] if tool in inert.INPUT_TOOLS else []
                result=assess(rows,hooks); check=Mock()
                self.assertTrue(inert.Guard(check).check(result,final=True,now=101))
                check.assert_called_once()
                self.assertEqual(len(result['recoveries']),1)

    def test_other_output_kind_identity_time_and_declaration_refuse(self):
        call,output=pair()
        for changes in ({'output':'result'}, {'output':inert.HOST_REFUSAL+'\n'},
                        {'output':{'text':inert.HOST_REFUSAL}}, {'type':'function_call_output'},
                        {'internal_chat_message_metadata_passthrough':{'turn_id':'other','create_time':100.3}},
                        {'_rollout_timestamp':timestamp(105.01)}):
            with self.subTest(changes=changes),self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
                assess(items(call,{**output,**changes}))
        for changes in ({'name':'unknown'},{'type':'function_call'},{'namespace':'other'}):
            with self.subTest(changes=changes),self.assertRaises(ValueError):
                assess(items({**call,**changes},output))
        rows=items(call,output);rows[0]['tools']=copy.deepcopy(DECLARATION)
        rows[0]['tools'][0]['description']='changed'
        with self.assertRaisesRegex(ValueError,'CODEX_TOOL_DECLARATION_CHANGED'):assess(rows)
        for rows in (items(call,output,output),items(call,call,output),items(output,call)):
            with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):assess(rows)

    def test_late_record_waits_boundedly_and_final_audit_never_waits(self):
        call,output=pair();guard=inert.Guard(Mock())
        self.assertFalse(guard.check(assess(items(call)),now=100.1))
        self.assertTrue(guard.check(assess(items(call,output)),now=101))
        for now in (105.01,106):
            guard=inert.Guard(Mock());guard.check(assess(items(call)),now=100.1)
            with self.subTest(now=now):
                self.assertTrue(guard.check(assess(items(call,output)),now=now))
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
            inert.Guard(Mock()).check(assess(items(call)),final=True,now=100.1)
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
            inert.Guard(Mock()).check(assess(items(call)),now=105.01)

    def test_slow_configuration_does_not_spend_missing_proof_deadline(self):
        at=time.time();call,output=pair(at=at)
        checker=Mock(side_effect=lambda:time.sleep(5.1))
        guard=inert.Guard(checker)
        self.assertFalse(guard.check(assess(items(call))))
        self.assertFalse(guard.check(assess(items(call))))
        self.assertTrue(guard.check(assess(items(call,output))))
        self.assertEqual(checker.call_count,1)

    def test_only_own_check_time_is_excluded_and_native_deadline_stays_strict(self):
        clock=[100.1]
        def slow_check():clock[0]+=5.1
        call,output=pair();checker=Mock(side_effect=slow_check)
        with patch.object(inert.time,'time',side_effect=lambda:clock[0]):
            guard=inert.Guard(checker)
            self.assertFalse(guard.check(assess(items(call))))
            clock[0]+=4.8
            self.assertFalse(guard.check(assess(items(call))))
            clock[0]+=.2
            with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
                guard.check(assess(items(call)))
            self.assertEqual(checker.call_count,1)
        output['_rollout_timestamp']=timestamp(105.01)
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
            assess(items(call,output))

    def test_hook_requires_exact_argument_call_thread_and_denial(self):
        for tool in sorted(inert.INPUT_TOOLS):
            call,output=pair(tool);row=hook(tool)
            self.assertTrue(assess(items(call,output))['pending'])
            self.assertFalse(assess(items(call),[row])['pending'])
            self.assertEqual(assess(items(call),[row])['recoveries'][0]['evidence'],'hook-deny')
            with self.assertRaises(ValueError):assess(items(call,{**output,'output':'unexpected'}),[row])
            for change in ({'tool':'request_user_input_async' if tool=='request_user_input' else 'request_user_input'},
                           {'session_id':'wrong'}, {'input_sha256':'wrong'}, {'at':106}):
                with self.subTest(tool=tool,change=change),self.assertRaises(ValueError):
                    assess(items(call,output),[{**row,**change}])
            for change in ({'tool_use_id':'wrong'}, {'decision':'allow'}):
                result=assess(items(call,output),[{**row,**change}])
                with self.subTest(change=change),self.assertRaises(ValueError):
                    inert.Guard(Mock()).check(result,final=True,now=101)
            guard=inert.Guard(Mock())
            self.assertFalse(guard.check(assess(items(),[row]),now=100.4))
            self.assertTrue(guard.check(assess(items(call,output),[row]),now=100.6))

    def test_cap_per_invocation_survives_multiple_native_turns_and_resume(self):
        first=pair(ident='one');second=pair(ident='two');third=pair(ident='three')
        self.assertEqual(len(assess(items(*first,*second))['recoveries']),2)
        with self.assertRaises(ValueError):assess(items(*first,*second,*third))
        third=pair(ident='three',turn='next-turn')
        result=assess(items(*first,*second,*third))
        with self.assertRaises(ValueError):inert.Guard(Mock()).check(result,final=True,now=101)
        self.assertTrue(inert.Guard(Mock(),previous=['one','two']).check(result,final=True,now=101))

    def test_configuration_must_pass_at_recovery_and_final_audit(self):
        result=assess(items(*pair()))
        for checker in (None,Mock(side_effect=ValueError('CODEX_CONFIGURATION_CHANGED'))):
            with self.assertRaises(ValueError):inert.Guard(checker).check(result,final=True,now=101)
        checker=Mock();guard=inert.Guard(checker)
        guard.check(result,now=101);guard.check(result,now=102)
        self.assertEqual(checker.call_count,1)
        checker.side_effect=ValueError('CODEX_CONFIGURATION_CHANGED')
        with self.assertRaises(ValueError):guard.check(result,final=True,now=103)

    def test_configuration_once_per_new_refusal_and_again_at_final_audit(self):
        first=pair(ident='one');second=pair(ident='two')
        checker=Mock();guard=inert.Guard(checker)
        guard.check(assess(items(first[0])),now=100.1)
        guard.check(assess(items(*first)),now=101)
        guard.check(assess(items(*first,*second)),now=102)
        guard.check(assess(items(*first,*second)),now=103)
        self.assertEqual(checker.call_count,2)
        guard.check(assess(items(*first,*second)),final=True,now=106)
        self.assertEqual(checker.call_count,3)
        checker.reset_mock()
        guard=inert.Guard(checker,previous=['one'])
        guard.check(assess(items(*first)),now=107)
        checker.assert_not_called()
        guard.check(assess(items(*first,*second)),now=108)
        checker.assert_called_once()

    def test_call_arriving_during_configuration_excludes_only_overlapping_time(self):
        clock=[100.1]
        def slow_check():clock[0]+=5.1
        first=pair(ident='one');second=pair(ident='two',at=102)
        with patch.object(inert.time,'time',side_effect=lambda:clock[0]):
            guard=inert.Guard(slow_check)
            guard.check(assess(items(*first)))
            self.assertFalse(guard.check(assess(items(*first,second[0]))))
            clock[0]+=4.9
            self.assertFalse(guard.check(assess(items(*first,second[0]))))
            clock[0]+=.2
            with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
                guard.check(assess(items(*first,second[0])))

    def test_pending_timestamp_change_cannot_extend_observation_deadline(self):
        call,_=pair();guard=inert.Guard(Mock())
        self.assertFalse(guard.check(assess(items(call)),now=100.1))
        call['_rollout_timestamp']=timestamp(104)
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):
            guard.check(assess(items(call)),now=105.1)

    def test_inert_user_input_does_not_become_facts_delivery(self):
        call,output=pair('request_user_input')
        fact={'type':'function_call','name':'operation','call_id':'facts','arguments':'{"operation":"status"}'}
        answer={'type':'function_call_output','call_id':'facts','output':'facts-result'}
        rows=items(call,output,fact,answer)
        delivered=client.delivery_window(rows,hooks=[hook('request_user_input')],thread='thread',configuration_check=Mock())
        self.assertEqual([r['call_id'] for r in delivered['deliveries']],['facts'])
        with self.assertRaises(ValueError):client.delivery_window(rows,hooks=[hook('request_user_input')],thread='thread')

    def test_compaction_cannot_invent_or_erase_a_refusal(self):
        helper=fixtures.CompactionTests();checkpoint=helper.checkpoint(True)
        call,output=pair()
        checkpoint['replacement_history'] += [call,output]
        checkpoint['replacement_history_metadata'] += [{},{}]
        rows=items(call,output,{'type':'_compaction_checkpoint','payload':checkpoint})
        self.assertEqual(len(assess(rows)['recoveries']),1)
        changed=copy.deepcopy(rows);changed[-1]['payload']['replacement_history'][-1]['output']='executed'
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):assess(changed)
        rows=items({'type':'_compaction_checkpoint','payload':checkpoint})
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):assess(rows)
        rows=items(call,{**output,'output':'executed'},{'type':'_compaction_checkpoint','payload':checkpoint})
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):assess(rows)


class NativeFormatStubTests(fixtures.ProfileFixture, unittest.TestCase):
    def hook_fixture(self):
        folder=self.profile/'auth-config/sessions';folder.mkdir()
        (folder/'rollout-stub.jsonl').write_text(json.dumps({'type':'session_meta','payload':{'id':'thread'}})+'\n'+
            ''.join(json.dumps(event(v))+'\n' for v in items(*pair())))
        client.save(self.profile/'state.json',{'thread_id':'thread','runs':[{'status':'running','prior_call_ids':[]}]})
        return json.loads((self.profile/'policy.json').read_text()), {
            'hook_event_name':'PreToolUse','tool_name':client.TOOL,'session_id':'thread'}

    def test_facts_hook_uses_small_pins_without_full_verification(self):
        policy,request=self.hook_fixture()
        with patch.object(client,'verify',side_effect=AssertionError('full verification in hook')):
            for _ in range(3):
                self.assertEqual(client.hook_decision(policy,request)['hookSpecificOutput']['permissionDecision'],'allow')

    def test_facts_hook_refuses_changed_pins_and_policy_identity(self):
        policy,request=self.hook_fixture()
        for name in ('config.json','policy.json','prompt.md','message.txt','offered-tool-policy.json'):
            path=self.profile/name;before=path.read_bytes()
            try:
                path.write_bytes(before+b' ')
                with self.subTest(name=name):
                    self.assertEqual(client.hook_decision(policy,request)['hookSpecificOutput']['permissionDecision'],'deny')
            finally:path.write_bytes(before)
        launch=self.profile/'launch.json';before=launch.read_bytes()
        try:
            client.save(launch,{**self.config,'tool_declaration_sha256':'0'*64})
            self.assertEqual(client.hook_decision(policy,request)['hookSpecificOutput']['permissionDecision'],'deny')
        finally:launch.write_bytes(before)
        self.assertEqual(client.hook_decision({**policy,'session_home':str(self.root)},request)
                         ['hookSpecificOutput']['permissionDecision'],'deny')

    def fake(self, scenario):
        # The original native event shape is retained. Only IDs, timestamps and
        # the terminal outcome change; no real client or network is invoked.
        fixture=copy.deepcopy(OBSERVED)
        if scenario=='user':
            call,output=pair('request_user_input')
            call.pop('_rollout_timestamp');output.pop('_rollout_timestamp')
            fixture={'call':call,'output':output}
        if scenario=='long':fixture['call']['input']='#'+'x'*911
        program='''#!INTERPRETER
import json,os,sys,time
from datetime import datetime,timezone
from pathlib import Path
if sys.argv[-2:]==['login','status']:
 print('Logged in using ChatGPT');sys.exit(0)
sys.stdin.read()
home=Path(os.environ['CODEX_HOME']);folder=home/'sessions';folder.mkdir(exist_ok=True)
p=folder/'rollout-stub.jsonl'
def record(payload):
 with p.open('a') as f:f.write(json.dumps({'timestamp':datetime.now(timezone.utc).isoformat(),'type':'response_item','payload':payload})+'\\n')
def emit(v):print(json.dumps(v),flush=True)
if not p.exists():
 p.write_text(json.dumps({'type':'session_meta','payload':{'id':'thread'}})+'\\n')
 record({'type':'additional_tools','tools':DECLARATION_VALUE})
emit({'type':'thread.started','thread_id':'thread'});emit({'type':'turn.started'})
turn='turn-'+str(time.time());fixture=FIXTURE_VALUE
for i in range(COUNT):
 call=dict(fixture['call']);output=dict(fixture['output']);ident=turn+'-'+str(i)
 for item in (call,output):item['call_id']=ident
 call['internal_chat_message_metadata_passthrough']={'turn_id':turn,'create_time':time.time()-STREAM_SECONDS}
 record(call);time.sleep(DELAY)
 if call['name']=='request_user_input':
  with (home.parent/'hooks.jsonl').open('a') as f:
   import hashlib
   f.write(json.dumps({'tool':call['name'],'tool_use_id':ident,'session_id':'thread',
    'input_sha256':hashlib.sha256(b'{}').hexdigest(),'decision':'deny','at':time.time()})+'\\n')
 output['internal_chat_message_metadata_passthrough']={'turn_id':turn,'create_time':time.time()}
 output['output']=OUTPUT_VALUE
 record(output)
if OUTPUT_VALUE in ('code-mode host is disabled','Tool call blocked by PreToolUse hook: STRUCTURED_PASS_DENY. Tool: request_user_input') and COUNT<=2:
 import subprocess
 request={'hook_event_name':'PreToolUse','tool_name':'mcp__facts__operation','session_id':'thread',
          'tool_use_id':turn+'-facts','tool_input':{'operation':'status'}}
 checked=subprocess.run([sys.executable,'-B',HOOK_SCRIPT,'hook','--policy',str(home.parent/'policy.json')],
  input=json.dumps(request),text=True,capture_output=True)
 assert checked.returncode==0 and json.loads(checked.stdout)['hookSpecificOutput']['permissionDecision']=='allow',checked.stderr
record({'type':'function_call','name':'operation','call_id':turn+'-facts','arguments':'{"operation":"status"}'})
record({'type':'function_call_output','call_id':turn+'-facts','output':'facts-result'})
emit({'type':'item.completed','item':{'type':'mcp_tool_call','server':'facts','tool':'operation'}})
emit({'type':'turn.completed','usage':{'input_tokens':1,'cached_input_tokens':0,'output_tokens':1}})
'''
        count,delay,output={'normal':(1,.35,inert.HOST_REFUSAL),'wrong':(1,.01,'executed'),
                            'long':(1,.35,inert.HOST_REFUSAL),
                            'cap':(3,.01,inert.HOST_REFUSAL),'timeout':(1,5.2,inert.HOST_REFUSAL),
                            'user':(1,.35,fixture['output']['output']),
                            'two':(2,.02,inert.HOST_REFUSAL)}[scenario]
        for key,value in {'INTERPRETER':sys.executable,'DECLARATION_VALUE':repr(DECLARATION),
                          'FIXTURE_VALUE':repr(fixture),'COUNT':str(count),'DELAY':str(delay),'OUTPUT_VALUE':repr(output)}.items():
            program=program.replace(key,value)
        program=program.replace('HOOK_SCRIPT',repr(client.__file__))
        program=program.replace('STREAM_SECONDS','6.5' if scenario=='long' else '0')
        self.client.write_text(program);self.client.chmod(0o700)
        self.config['client_sha256']=client.sha(self.client);client.save(self.profile/'launch.json',self.config)
        client.save(self.profile/'authorization.json',{'authorized':True,'owner_message':'offline stub only',
            'launch_sha256':client.sha(self.profile/'launch.json'),'purpose':'access_preflight',
            'token_response_caps':'none_usage_reporting_only','deadline':time.time()+25})

    def run_stub(self):
        with patch.dict(os.environ,{'NESREV_HEAVY_RUN_LOCK':str(self.root/'lock'),'NESREV_HEAVY_RUN_ID':'stub'}):
            return client.run(self.profile)

    def test_late_native_refusal_continues_through_real_runner_and_audit(self):
        self.fake('normal');row=self.run_stub()
        self.assertEqual(row['status'],'finished');self.assertTrue(row['processes_reconciled'])
        audit=json.loads((self.profile/'runs'/row['id']/'session-audit.json').read_text())
        self.assertEqual(len(audit['inert_refusals']['recoveries']),1)
        client.enforce_session(audit,configuration_check=lambda:client.verify(self.profile))
        result=client.investigation_audit(self.profile/'auth-config','thread',profile_root=self.profile)
        self.assertEqual(len(result['calls']),1)
        self.assertIn(inert.PROMPT,(self.profile/'prompt.md').read_text())

    def test_long_streamed_call_recovers_through_runner_hook_and_audit(self):
        self.fake('long');row=self.run_stub()
        self.assertEqual(row['status'],'finished')
        audit=json.loads((self.profile/'runs'/row['id']/'session-audit.json').read_text())
        self.assertEqual(len(audit['inert_refusals']['recoveries']),1)
        client.enforce_session(audit,configuration_check=lambda:client.verify(self.profile))

    def test_prepared_policy_lists_every_offered_tool_and_is_pinned(self):
        path=self.profile/'offered-tool-policy.json';policy=json.loads(path.read_text())
        self.assertEqual(set(policy['tools']),client.OFFERED_TOOLS)
        self.assertEqual((policy['per_invocation'],policy['refusal_seconds']),(2,5))
        client.verify(self.profile)
        path.write_text('{}')
        with self.assertRaisesRegex(ValueError,'CODEX_CONFIGURATION_CHANGED'):client.verify(self.profile)

    def test_two_each_on_resume_not_two_for_lifetime(self):
        self.fake('two');self.run_stub();second=self.run_stub()
        self.assertTrue(second['continuation']);self.assertEqual(second['status'],'finished')

    def test_user_input_denial_does_not_poison_following_facts_hook(self):
        self.fake('user');row=self.run_stub()
        self.assertEqual(row['status'],'finished')
        delivered=client.investigation_audit(self.profile/'auth-config','thread',profile_root=self.profile)
        self.assertEqual(len(delivered['calls']),1)

    def test_facts_hook_uses_invocation_boundary_not_current_history(self):
        folder=self.profile/'auth-config/sessions';folder.mkdir()
        rows=items(*(v for i in range(3) for v in pair(ident=str(i),turn='turn-'+str(i))))
        (folder/'rollout-stub.jsonl').write_text(json.dumps({'type':'session_meta','payload':{'id':'thread'}})+'\n'+
            ''.join(json.dumps(event(v))+'\n' for v in rows))
        state={'thread_id':'thread','runs':[{'status':'running','prior_call_ids':[]}]}
        client.save(self.profile/'state.json',state)
        policy=json.loads((self.profile/'policy.json').read_text())
        request={'hook_event_name':'PreToolUse','tool_name':client.TOOL,'session_id':'thread'}
        self.assertEqual(client.hook_decision(policy,request)['hookSpecificOutput']['permissionDecision'],'deny')
        state['runs'][0]['prior_call_ids']=['0','1'];client.save(self.profile/'state.json',state)
        self.assertEqual(client.hook_decision(policy,request)['hookSpecificOutput']['permissionDecision'],'allow')

    def test_nonrefusal_stops(self):
        self.fake('wrong')
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):self.run_stub()

    def test_third_stops(self):
        self.fake('cap')
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):self.run_stub()

    def test_no_refusal_within_deadline_stops(self):
        self.fake('timeout')
        with self.assertRaisesRegex(ValueError,'CODEX_FORBIDDEN_SESSION_CALL'):self.run_stub()


if __name__=='__main__':unittest.main()
