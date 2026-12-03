"""Price both review rounds, then check actual published pages before launch.

Preparation projects unchanged before/after record shapes, not an invented
candidate. Candidate-dependent growth is rechecked against the same policy.
"""
import copy
from pathlib import Path

import structured_editor_resume as resume
from structured_pass import bridge, corridor_capacity as capacity, editor_admission as editor
from structured_pass import investigation as inv, rename_service, review_pages, window_coverage
from structured_pass.producer import require, sha
from structured_pass.retained_service import RetainedReviewService

READING_RULE = ('The shared task\'s edit-preparation steps apply to the implementer. As reviewer, '
    'read the accepted transition and handoffs, then use published before/after review pages for '
    'changed operands; do not request the pre-edit investigation-edit-targets input after publication. '
    'Mandatory full-range review pages use this reviewer\'s conversation allowance. The eight-request '
    'and 400 KiB per-question limits still apply to additional semantic evidence questions. '
    'For published review pages, obtain ticket and edge identities from your own status. '
    'Use limit=40 and follow next_offset without changing the edge. Keep already-read unchanged '
    'edges in this review thread; read every new edge completely. Repeated reads still consume '
    'the conversation allowance.\n')


def artifacts(config):
    assembly = resume.effective_assembly(config, 'reviewer')
    path, _, prompt = resume.role_paths(config, 'reviewer')
    require(READING_RULE in prompt.read_text(), 'PAIR_INPUTS_CHANGED')
    return {'prompt': editor.stamp(prompt.read_bytes()), 'assembly': editor.stamp(path.read_bytes()),
            'declaration': editor.stamp(inv.canonical(bridge.tool_listing('reviewer', 'corridor'))),
            'budget': assembly['startup']['budget'], 'preparation': config['editor_resume']}


def projection(flow):
    """Full statement pairs for every target; never a semantic edit proposal."""
    generation = flow.config['catalog']['binding']['generation']
    model = flow.controller.editor.model(generation)
    rows = []
    for ident in flow.config['edit_targets']:
        node = model.node(ident)
        if node in model.declaration_records:
            row = {'kind': 'rename', 'declaration_id': ident,
                   'before': rename_service.neighbor_view(model, node),
                   'after': rename_service.neighbor_view(model, node),
                   'use_count': sum(d == node for d in model.bindings.values())}
        else:
            statement = model.statement(node)
            side = {'record': statement,
                    'reference': statement['expressions'][0] if statement['expressions'] else None,
                    'lexical_owner_id': model.ids[model.owners[node]] if model.owners[node] is not None else None}
            row = {'kind': 'rename_use', 'declaration_id': ident, 'reference_id': ident,
                   'before': side, 'after': copy.deepcopy(side), 'neighbors_omitted': True}
        rows.append(row)
    # Retained review repeats these identities on each page. Use their full
    # encoded lengths, including the optional later-publication window.
    artifact = 'E-'+'0'*64
    evidence = {'artifact_id': artifact, 'content_id': '0'*64, 'tooling_id': '0'*64}
    base = {'generation': artifact, 'base_generation': artifact, 'selection_basis': 'edit_provenance',
        'review_code_sha256': '0'*64, 'changes': [], 'total_changes': len(rows),
        'total_pages': len(rows)+1, 'offset': 1, 'page_kind': 'change', 'next_offset': None,
        'limits': ['Shows stored edit provenance for supported operations; arbitrary history alignment is not implemented.'],
        'evidence': {'before': evidence, 'after': evidence},
        'review_window': {'anchor_artifact': artifact, 'previous_artifact': artifact,
            'scope': 'Changes after this published anchor; earlier changes remain in its review ticket.'}}
    calls = []
    for round_number in (1, 2):
        job = 'review-round-'+str(round_number)
        calls.append({'job': job+'-metadata', 'operation': 'review',
            'arguments': {'ticket': artifact, 'generation': artifact, 'base_generation': artifact,
                          'offset': 0, 'limit': 40}, 'wire_bytes': 24576, 'reservation': True})
        offset = 1
        while offset is not None:
            page = review_pages.pack({**base, 'offset': offset}, ([row] for row in rows[offset-1:]), 40)
            editor.emit(calls, job, 'review', {'ticket': artifact, 'generation': artifact,
                'base_generation': artifact, 'offset': offset, 'limit': 40}, page)
            offset = page['next_offset']
    return calls


def price(calls, report):
    return capacity.price(calls, report['artifacts']['budget'], **report['pricing'])


def pricing(editor_report, captured):
    # Preserve the editor's native framing basis; charge positive prompt and
    # service-declaration growth. This is not a new native framing measurement.
    growth = max(0, captured['prompt']['bytes']-editor_report['artifacts']['instructions']['bytes'])
    growth += max(0, captured['declaration']['bytes']-editor_report['artifacts']['native_declaration']['bytes'])
    return {'initial_tokens': editor_report['initial_tokens']+(growth*1000+2579)//2580,
            'overhead_bytes': 36751, 'overhead_request_bytes': 1088}


def bind(config, flow, editor_report):
    captured = artifacts(config)
    generation = flow.config['catalog']['binding']['generation']
    calls = []
    editor.emit(calls, 'startup-status', 'status', {}, flow.controller.dispatch('status', {}, 'reviewer'))
    for ident in editor_report['startup_ids']:
        offset = 0
        while offset is not None:
            args = {'generation': generation, 'input_id': ident, 'offset': offset, 'limit': 8192}
            page = flow.controller.dispatch('input', args, 'reviewer')
            editor.emit(calls, 'startup-'+ident, 'input', args, page)
            offset = page['next_offset']
    calls += copy.deepcopy([c for c in editor_report['actual_calls'] if not c['job'].startswith('startup-')])
    calls += copy.deepcopy([c for c in editor_report['priced_calls'] if c.get('reservation')])
    report = {'schema': 'resumed-reviewer-admission-v1', 'session': str(flow.controller.root),
        'plan_sha256': sha(flow.root/'plan.json'), 'edit_targets': flow.config['edit_targets'],
        'artifacts': captured, 'base_calls': calls, 'review_calls': projection(flow),
        'pricing': pricing(editor_report, captured),
        'assumptions': ['Two full-envelope review projections with the delivered limit=40.',
            'The shared evidence charge retains the editor operand pages as conservative headroom; the reviewer reads published operands instead.',
            'Unchanged before/after shapes; future names, document diffs and findings are not measured.',
            'The 48000-token lifecycle reserve remains charged; actual published review pages are checked before launch.',
            'No credit for a smaller actual review; repeated reads beyond the recipe remain caller-accounted.',
            'Reviewer native framing uses the retained editor basis, not a new native measurement.']}
    report['price'] = price(calls+report['review_calls'], report)
    return report


def verify(controller, config):
    report = resume.read(controller.root/'reviewer-resume-admission.json')
    editor_report = resume.read(controller.root/'editor-resume-admission.json')
    _, flow = resume.verify_restoration(config['editor_resume']['restoration'], historical=True)
    require(report['schema'] == 'resumed-reviewer-admission-v1' and
            report['session'] == str(controller.root) and report['plan_sha256'] == sha(flow.root/'plan.json') and
            report['edit_targets'] == flow.config['edit_targets'] and artifacts(config) == report['artifacts'] and
            projection(flow) == report['review_calls'], 'PAIR_INPUTS_CHANGED')
    # The declared startup is shared; bind every measured page and every
    # existing reservation, rather than accepting an arithmetically valid subset.
    required = editor_report['actual_calls']+[c for c in editor_report['priced_calls'] if c.get('reservation')]
    require(report['base_calls'] == required and report['pricing'] == pricing(editor_report, report['artifacts']),
            'PAIR_INPUTS_CHANGED')
    require(price(report['base_calls']+report['review_calls'], report) == report['price'] and
            report['price']['passed'], 'PAIR_INPUTS_CHANGED')
    return report


def before_turn(root, config, state, status):
    """Measure every published edge needed by this continuing reviewer thread."""
    from structured_pass.launcher import Corridor
    controller = Corridor(config['session'])
    reviewer = resume.read(Path(config['profiles']['reviewer'])/'launch.json')
    report = verify(controller, reviewer)
    histories = [r['before'] for r in state['turns'] if r['role'] == 'reviewer']+[status]
    edges = {}
    for item in histories:
        for base, head in item['handoff']['coverage']['required_edges']:
            edges[(base, head)] = head
    calls = []
    for (base, head), ticket in edges.items():
        require([base, head] in window_coverage.window(controller.config['store'], ticket)['edges'],
                'CORRIDOR_OUTSIDE_PASS')
        path = controller.root/'review-cache'/ticket
        retained = RetainedReviewService(path) if path.exists() else RetainedReviewService.from_publication(
            path, controller.config['store'], ticket)
        offset = 0
        while offset is not None:
            args = {'ticket': ticket, 'generation': head, 'base_generation': base, 'offset': offset, 'limit': 40}
            page = retained.review(head, base, offset, 40)
            editor.emit(calls, 'published-review', 'review', args, page)
            offset = page['next_offset']
    base_calls = [copy.deepcopy(c) for c in report['base_calls'] if c['job'] != 'startup-status']
    editor.emit(base_calls, 'startup-status', 'status', {}, histories[0])
    if len(histories) == 1:
        calls += copy.deepcopy([c for c in report['review_calls'] if c['job'].startswith('review-round-2')])
    else:
        editor.emit(base_calls, 'continued-review-status', 'status', {}, status)
    actual = price(base_calls+calls, report)
    require(actual['passed'], 'PAIR_INPUTS_CHANGED')
    return {'prepared': report['price'], 'actual': actual, 'published_edges': len(edges),
            'priced_pages_sha256': inv.identity(calls), 'future_round_reserved': len(histories) == 1}
