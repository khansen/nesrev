"""Restore an admitted investigation for a new, separately authorized editor.

Evidence manifests and service readers stay immutable. The restored workspace,
launch budget and client contexts are new; no old invocation is retried.
"""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import structured_retention as retention

from structured_pass import investigation as inv, service, startup_inputs
from structured_pass.investigation_workflow import Workflow
from structured_pass.launcher import Corridor
from structured_pass.producer import require, sha
from structured_pass.publication import immutable_file, persistent_root


EDITING_ROLES = ['implementer', 'reviewer', 'implementer', 'reviewer', 'implementer']
BUDGET_KEYS = ('window_tokens', 'startup_tokens', 'lifecycle_tokens',
               'margin_tokens', 'bytes_per_1000_tokens')
INVENTORY_READER_DELTA = frozenset(('artifact_edits.py', 'investigation_workflow.py', 'rename_service.py', 'mixed_documents.py',
                                  'source_edits.py'))


def read(path):
    return json.loads(Path(path).read_bytes())


def save(path, value):
    service.write_json(Path(path), value)


def source_pins(source):
    return retention.check_pins(source['pins'], source.get('retained_pins'))


def retain_source(evidence, destination, copies=None):
    """Bind hash-equal historical copies without rewriting any native artifact."""
    result = copy.deepcopy(evidence)
    require('retained_pins' not in result, 'RETENTION_ALREADY_PREPARED')
    result['retained_pins'] = retention.retain(result['pins'], destination, copies)
    source_pins(result)
    return result


def transition(flow, audits, *, historical=False):
    """Recompute admission without writing the original workflow or editor."""
    state = flow.checked(historical=historical)
    require(state['active'] is None and state['editing'], 'INVESTIGATION_TRANSITION_INVALID')
    entries = flow.config['partitions']['entries']
    require(set(audits) == {e['id'] for e in entries}, 'INVESTIGATION_TRANSITION_INVALID')
    completed = set()
    checkpoints = []
    for entry in entries:
        saved = flow.check_saved(entry['id'], audits[entry['id']], state)
        require(not any(claim.get('conflicts') for claim in saved['claims']), 'INVESTIGATION_CONFLICT')
        completed.update(saved['coverage']['completed'])
        checkpoints.append(saved['sha256'])
    require(completed == set(flow.config['catalog']['units']), 'INVESTIGATION_COVERAGE_INCOMPLETE')
    receipt = {'plan_sha256': sha(flow.root/'plan.json'), 'checkpoints': checkpoints,
               'coverage_sha256': inv.identity(sorted(completed))}
    require(receipt == state['editing'] and inv.identity(receipt) ==
            flow.controller.editor.state['investigation_gate']['editing_admitted'], 'INVESTIGATION_CHANGED')
    flow.check_handoff_cap(state)
    return receipt


def untouched(controller):
    state = controller.checked_editor()
    require(state['current'] == state['pass_start_generation'] and not state['candidates'] and
            len(state['generations']) == 1 and not next(iter(state['generations'].values())).get('artifact') and
            not (controller.root/'closed.json').exists() and
            not (controller.root/'handoff/.agents/current.json').exists(), 'PAIR_RECOVERY_REQUIRED')


def inspect(source_pair, expected_transition):
    """Validate the stopped attempt and its native evidence before restoration."""
    import structured_codex_client as codex
    import structured_pair_launcher as pair
    from structured_pass import session_plan
    source_pair = Path(source_pair).resolve(strict=True)
    config = pair.verify(source_pair)
    require('session_plan' in config and 'editor_resume' not in config, 'PAIR_RECOVERY_REQUIRED')
    state = read(source_pair/'state.json')
    investigators = config['session_plan']['investigators']
    require(state['stop'] == 'unfinished' and len(state['turns']) == len(investigators)+1 and
            all(row['result'] == 'checkpoint' for row in state['turns'][:-1]) and
            state['turns'][-1]['result'] == 'unfinished' and
            state['turns'][-1]['role'] == 'implementer', 'PAIR_RECOVERY_REQUIRED')
    controller = Corridor(config['session'])
    untouched(controller)
    flow = Workflow(config['session_plan']['workflow'], controller)
    audits = session_plan.audits(config, [row['entry_id'] for row in investigators])
    receipt = transition(flow, audits)
    require(receipt == expected_transition, 'INVESTIGATION_CHANGED')
    editor = Path(config['profiles']['implementer'])
    native = read(editor/'state.json')
    require(not native.get('halted') and len(native['runs']) == 1 and
            native['runs'][0]['status'] == 'finished', 'PAIR_RECOVERY_REQUIRED')
    codex.require_quiescent_runs(native, codex.verify(editor))
    reviewer = Path(config['profiles']['reviewer'])
    require(not read(reviewer/'budget.json')['runs'], 'PAIR_RECOVERY_REQUIRED')
    paths = [source_pair/'launch.json', source_pair/'state.json', source_pair/'authorization.json',
             controller.root/'session.json', controller.editor.state_path,
             flow.root/'plan.json', flow.root/'state.json', editor/'state.json', reviewer/'budget.json']
    paths.extend(Path(path) for path in config['files'])
    for profile in [editor, *[Path(row['profile']) for row in investigators]]:
        prepared = read(profile/'launch.json')
        paths.extend(Path(path) for path in prepared['files'])
        paths.extend((profile/'launch.json', profile/'state.json', Path(prepared['client']),
                      Path(prepared['code_host']), profile/'hooks.jsonl'))
        paths.extend(codex.auth_home(profile, prepared).glob('sessions/**/rollout-*.jsonl'))
    for row in state['turns']:
        path = source_pair/'turns'/row['id']/'process.json'
        process = read(path)
        require(process.get('exit_code') == 0 and process.get('processes_reconciled') is True and
                not process.get('error') and not process.get('cleanup_error'), 'PAIR_RECOVERY_REQUIRED')
        pair.processes.require_quiescent({'runs': [process]})
        paths.append(path)
    return {'source_pair': str(source_pair), 'session': str(controller.root),
            'workflow': str(flow.root), 'store': controller.config['store'],
            'pins': {str(path): sha(path) for path in set(paths)}, 'audits': audits,
            'transition': receipt, 'consumed_invocations': len(state['turns']),
            'source_grant': read(source_pair/'authorization.json')}


def relocate(value, roots):
    """Relocate storage paths only; callers keep evidence payloads untouched."""
    if isinstance(value, dict):
        return {key: relocate(item, roots) for key, item in value.items()}
    if isinstance(value, list):
        return [relocate(item, roots) for item in value]
    if isinstance(value, str):
        for old, new in roots:
            if value == old or value.startswith(old+'/'):
                return new+value[len(old):]
    return value


def restore(destination, evidence):
    """Copy a quiescent pre-edit session without rebinding its evidence IDs."""
    destination = persistent_root(destination)
    require(not destination.exists(), 'PAIR_ALREADY_PREPARED')
    source_pins(evidence)
    source = Corridor(evidence['session'])
    untouched(source)
    source_flow = Workflow(evidence['workflow'], source)
    require(transition(source_flow, evidence['audits']) == evidence['transition'], 'INVESTIGATION_CHANGED')
    origins = [Path(evidence[key]).resolve() for key in ('session', 'workflow', 'store')]
    require(all(not destination.is_relative_to(path) and not path.is_relative_to(destination)
                for path in origins), 'PAIR_CONFIGURATION_CHANGED')
    destination.mkdir(parents=True)
    session, workflow, store = (destination/name for name in ('session', 'workflow', 'store'))
    roots = [(str(old), str(new)) for old, new in zip(origins, (session, workflow, store))]
    for old, new in zip(origins, (session, workflow, store)):
        shutil.copytree(old, new, symlinks=True)
    # Never carry an old launch admission into the new profiles.
    for name in ('editor-admission.json', 'corridor-capacity.json'):
        (session/name).unlink(missing_ok=True)
    for name in ('session.json', 'editor/state.json', 'implementer-verdicts.json', 'reviewer-verdicts.json'):
        path = session/name
        save(path, relocate(read(path), roots))
    for path in session.glob('**/gate-tmp'):
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
            path.mkdir()
    controller = Corridor(session)
    untouched(controller)
    flow = Workflow(workflow, controller)
    require((workflow/'plan.json').read_bytes() == (origins[1]/'plan.json').read_bytes(), 'INVESTIGATION_CHANGED')
    require(transition(flow, evidence['audits']) == evidence['transition'], 'INVESTIGATION_CHANGED')
    record = {'schema': 'editor-resume-v1', 'source': {key:value for key,value in evidence.items() if key != 'audits'},
              'session': str(session), 'workflow': str(workflow), 'store': str(store),
              'transition': evidence['transition'], 'audits': {}}
    for entry, audit in evidence['audits'].items():
        path = destination/'audits'/(entry+'.json')
        immutable_file(path, inv.canonical(audit))
        record['audits'][entry] = {'path': str(path), 'sha256': sha(path)}
    immutable_file(destination/'resume.json', inv.canonical(record))
    source_pins(evidence)
    return record


def restore_inventory_delivery(destination, evidence, previous_code):
    """Explicit pre-edit upgrade for the inventory-delivery correction only.

    The previous pinned reader first performs its unchanged restoration. The
    new reader must reproduce the entire catalog and accepted transition from
    the unchanged captures before the upgraded copy can be admitted. This is
    not permission to migrate a candidate, publication or changed evidence.
    """
    destination=persistent_root(destination)
    require(not destination.exists(),'PAIR_ALREADY_PREPARED')
    source_pins(evidence)
    previous_code=Path(previous_code).resolve()
    prior=read(Path(evidence['session'])/'editor/state.json')['reader_hashes']
    current=service.reader_hashes()
    changed={key for key in set(prior)|set(current) if prior.get(key)!=current.get(key)}
    require(changed and changed<=INVENTORY_READER_DELTA,'RESUME_READER_UPGRADE_UNSUPPORTED')
    program='''import json,sys
from pathlib import Path
sys.path.insert(0,sys.argv[1])
import structured_editor_resume as resume
request=json.load(sys.stdin)
resume.require(resume.service.reader_hashes()==request['readers'], 'RUNTIME_PROFILE_MISMATCH')
resume.restore(Path(request['destination']),request['evidence'])
'''
    result=subprocess.run([sys.executable,'-B','-c',program,str(previous_code/'scripts')],
        input=json.dumps({'destination':str(destination),'evidence':evidence,'readers':prior}),
        text=True,capture_output=True,timeout=120)
    require(result.returncode==0,'RESUME_PREVIOUS_READER_REFUSED')
    state_path=destination/'session/editor/state.json'
    state=read(state_path)
    require(state['reader_hashes']==prior,'RUNTIME_PROFILE_MISMATCH')
    state['reader_hashes']=current
    save(state_path,state)
    path=destination/'resume.json';record=read(path)
    record['reader_upgrade']={'kind':'inventory-delivery-v1','previous':prior,'current':current,
        'changed':sorted(changed),
        'source_state':str(Path(evidence['session'])/'editor/state.json')}
    save(path,record)
    # Any failure leaves an unadmitted disposable copy, never a usable result.
    verify_restoration(path)
    return record


def check_reader_upgrade(record, controller):
    upgrade=record.get('reader_upgrade')
    source=str(Path(record['source']['session'])/'editor/state.json')
    pins=source_pins(record['source'])
    require(source in pins,'RESUME_READER_UPGRADE_UNSUPPORTED')
    previous=read(pins[source])['reader_hashes']
    if upgrade is None:
        require(controller.editor.state['reader_hashes']==previous,'RESUME_READER_UPGRADE_UNSUPPORTED')
        return
    require(set(upgrade)=={'kind','previous','current','changed','source_state'} and
            upgrade['kind']=='inventory-delivery-v1','RESUME_READER_UPGRADE_UNSUPPORTED')
    require(upgrade['source_state']==source and source in record['source']['pins'],
            'RESUME_READER_UPGRADE_UNSUPPORTED')
    current=service.reader_hashes()
    changed=sorted(key for key in set(previous)|set(current) if previous.get(key)!=current.get(key))
    require(previous==upgrade['previous'] and current==upgrade['current'] and
            changed==upgrade['changed'] and changed and set(changed)<=INVENTORY_READER_DELTA and
            controller.editor.state['reader_hashes']==current,'RESUME_READER_UPGRADE_UNSUPPORTED')


def verify_restoration(path, *, historical=False):
    record = read(path)
    require(record['schema'] == 'editor-resume-v1', 'PAIR_CONFIGURATION_CHANGED')
    source_pins(record['source'])
    require(all(sha(row['path']) == row['sha256'] for row in record['audits'].values()), 'INVESTIGATION_CHANGED')
    controller = Corridor(record['session'])
    check_reader_upgrade(record, controller)
    flow = Workflow(record['workflow'], controller)
    if not historical:
        untouched(controller)
    audits = {name: read(row['path']) for name, row in record['audits'].items()}
    require(transition(flow, audits, historical=historical) == record['transition'], 'INVESTIGATION_CHANGED')
    return record, flow


def budget_from_decision(startup, decision, role='implementer'):
    """A new allocation is policy; it never changes the frozen input catalog."""
    if 'reviewer_budget' in decision:
        require(role == 'reviewer' and decision.get('decision') == 'approved', 'PAIR_INPUTS_CHANGED')
        context = decision['reviewer_budget']
        require(set(context) == set(BUDGET_KEYS) and all(context[key] == startup['budget'][key]
                for key in ('lifecycle_tokens', 'bytes_per_1000_tokens')), 'PAIR_INPUTS_CHANGED')
        return startup_inputs.allowance(context)
    require(decision.get('decision') == 'approved' and
            decision.get('old_startup_tokens') == startup['budget']['startup_tokens'] and
            type(decision.get('new_startup_tokens')) is int and
            decision['new_startup_tokens'] >= decision['old_startup_tokens'], 'PAIR_INPUTS_CHANGED')
    context = {key: startup['budget'][key] for key in BUDGET_KEYS}
    context['startup_tokens'] = decision['new_startup_tokens']
    return startup_inputs.allowance(context)


def role_paths(config, role):
    if role == 'implementer':
        return Path(config['input_assembly']), Path(config['workspace']), Path(config['input_assembly']).parents[1]/'prompt.md'
    row = config['roles']['reviewer']
    return Path(row['input_assembly']), Path(row['workspace']), Path(row['prompt'])


def persist_reviewer_workspace(profile):
    """Relocate fresh image workspaces before rendering; keep service readers unchanged."""
    from structured_client_workspace import require_source_free
    from structured_pass import input_delivery, subscription_client
    profile = retention.persistent(profile)
    require_source_free(profile)
    config = subscription_client.verify(profile)
    budget = read(profile/'budget.json')
    require(not budget['runs'] and not budget['authorized'] and
            not (profile/'authorization.json').exists() and 'editor_resume' not in config,
            'PAIR_PROFILES_NOT_FRESH')
    for role, row in config['roles'].items():
        old = Path(row['workspace'])
        new = profile/'workspaces'/role
        require(not new.exists() and {str(p) for p in old.iterdir()} == set(row['media']),
                'PAIR_CONFIGURATION_CHANGED')
        assembly = input_delivery.verify(config['session'], row['input_assembly'])
        prompt = Path(row['prompt'])
        suffix = input_delivery.prompt(assembly, old).encode()
        data = prompt.read_bytes()
        require(data.endswith(suffix), 'PAIR_TASK_CHANGED')
        new.mkdir(parents=True)
        media = {}
        for name, expected in row['media'].items():
            source = Path(name)
            require(not source.is_symlink() and sha(source) == expected, 'PAIR_CONFIGURATION_CHANGED')
            target = new/source.name
            immutable_file(target, source.read_bytes())
            media[str(target)] = expected
        policy = Path(row['settings']).with_name('policy.json')
        rules = read(policy)
        require(set(rules['reads']) == set(row['media']), 'PAIR_CONFIGURATION_CHANGED')
        rules['reads'] = list(media)
        save(policy, rules)
        prompt.write_bytes(data[:-len(suffix)]+input_delivery.prompt(assembly, new).encode())
        row.update(workspace=str(new), media=media)
        row['files'].update({str(policy):sha(policy), str(prompt):sha(prompt)})
    save(profile/'launch.json', config)
    budget['configuration_sha256'] = sha(profile/'launch.json')
    save(profile/'budget.json', budget)
    subscription_client.verify(profile)
    return config


def render(profile, role, restoration, decision):
    """Apply a pinned allocation to fresh role prompts, retaining their evidence assembly."""
    from structured_pass import input_delivery
    profile, restoration, decision = (Path(p).resolve(strict=True) for p in (profile, restoration, decision))
    record, flow = verify_restoration(restoration)
    config = read(profile/'launch.json')
    require(config['session'] == str(flow.controller.root) and role in ('implementer', 'reviewer') and
            'editor_resume' not in config, 'PAIR_PROFILE_MISMATCH')
    state = read(profile/('state.json' if role == 'implementer' else 'budget.json'))
    require(not state['runs'] and not state.get('authorized') and not (profile/'authorization.json').exists(),
            'PAIR_PROFILES_NOT_FRESH')
    assembly_path, workspace, prompt_path = role_paths(config, role)
    inherited = input_delivery.verify(config['session'], assembly_path)
    effective = copy.deepcopy(inherited)
    effective['startup']['budget'] = budget_from_decision(inherited['startup'], read(decision), role)
    options = {'facts_images': role == 'implementer'}
    old_suffix = input_delivery.prompt(inherited, workspace, **options).encode()
    new_suffix = input_delivery.prompt(effective, workspace, **options).encode()
    prompt = prompt_path.read_bytes()
    require(prompt.endswith(old_suffix), 'PAIR_TASK_CHANGED')
    prefix = prompt[:-len(old_suffix)]
    if role == 'reviewer':
        from structured_reviewer_admission import READING_RULE
        prefix += READING_RULE.encode()
    prompt_path.write_bytes(prefix+new_suffix)
    preparation = {'restoration': str(restoration), 'restoration_sha256': sha(restoration),
        'allocation_decision': str(decision), 'allocation_decision_sha256': sha(decision),
        'inherited_assembly_sha256': sha(assembly_path), 'prefix_sha256': inv.digest(prefix),
        'budget': effective['startup']['budget']}
    config['editor_resume'] = preparation
    pins = config['files'] if role == 'implementer' else config['roles']['reviewer']['files']
    pins.update({str(prompt_path): sha(prompt_path), str(restoration): sha(restoration),
                 str(decision): sha(decision), str(Path(__file__).resolve()): sha(__file__)})
    review_code = Path(__file__).with_name('structured_reviewer_admission.py')
    pins[str(review_code)] = sha(review_code)
    pins[str(Path(retention.__file__).resolve())] = sha(retention.__file__)
    save(profile/'launch.json', config)
    if role == 'reviewer':
        state['configuration_sha256'] = sha(profile/'launch.json')
        save(profile/'budget.json', state)
    return effective_assembly(config, role)


def effective_assembly(config, role):
    from structured_pass import input_delivery
    preparation = config['editor_resume']
    require(sha(preparation['restoration']) == preparation['restoration_sha256'] and
            sha(preparation['allocation_decision']) == preparation['allocation_decision_sha256'],
            'PAIR_CONFIGURATION_CHANGED')
    assembly_path, workspace, prompt_path = role_paths(config, role)
    inherited = input_delivery.verify(config['session'], assembly_path)
    require(sha(assembly_path) == preparation['inherited_assembly_sha256'], 'PAIR_INPUTS_CHANGED')
    effective = copy.deepcopy(inherited)
    effective['startup']['budget'] = budget_from_decision(inherited['startup'], read(preparation['allocation_decision']), role)
    require(effective['startup']['budget'] == preparation['budget'], 'PAIR_INPUTS_CHANGED')
    suffix = input_delivery.prompt(effective, workspace, facts_images=role == 'implementer').encode()
    prompt = prompt_path.read_bytes()
    require(prompt.endswith(suffix) and inv.digest(prompt[:-len(suffix)]) == preparation['prefix_sha256'],
            'PAIR_TASK_CHANGED')
    return effective


def editor_artifacts(controller, config, envelope):
    """Same artifact fields as normal admission, with verified effective policy."""
    import structured_codex_client as codex
    from structured_pass import declared_inputs, editor_admission as editor, bridge
    assembly = effective_assembly(config, 'implementer')
    path = Path(config['input_assembly']).parents[1]
    require(config['session'] == str(controller.root) and config['service_profile'] == 'corridor' and
            assembly['task'].encode() == (path/'message.txt').read_bytes(), 'PAIR_INPUTS_CHANGED')
    declaration = editor.native_candidate(envelope)
    model = controller.editor.model(controller.checked_editor()['pass_start_generation'])
    catalog = declared_inputs.load(model.capture)
    return {'instructions': editor.stamp((path/'prompt.md').read_bytes()),
        'message': editor.stamp((path/'message.txt').read_bytes()),
        'native_declaration': editor.stamp(inv.canonical(declaration)),
        'native_declaration_sha256': codex.declaration_hash(declaration),
        'service_listing': editor.stamp(inv.canonical(bridge.tool_listing('implementer', 'corridor'))),
        'assembly': editor.stamp(Path(config['input_assembly']).read_bytes()),
        'startup_inputs': {i['id']:i['sha256'] for i in catalog['items'] if i['kind'] != 'reference_image'},
        'budget': assembly['startup']['budget'], 'resume_preparation': config['editor_resume']}


def bind_admission(profile, baseline, initial_basis, previous, startup_ids, native_envelope):
    from structured_pass import editor_admission as editor, read_recipe
    profile = Path(profile).resolve()
    config = read(profile/'launch.json')
    record, flow = verify_restoration(config['editor_resume']['restoration'])
    artifacts = editor_artifacts(flow.controller, config, native_envelope)
    actual = editor.measure(flow, startup_ids)
    recipe = flow.editor_recipe()
    argument_check = read_recipe.verify(actual, recipe, artifacts['startup_inputs'])
    state = flow.checked()
    transition_bytes = flow.transition_wire_bytes(state['editing'], flow.handoffs(state))
    require(transition_bytes <= editor.CAPS['transition-index-and-receipt-wire-cap'], 'PAIR_INPUTS_CHANGED')
    totals = editor.bound_price(baseline, actual, artifacts['budget'], initial_basis,
                               {key:artifacts[key] for key in previous}, previous)
    return {'schema': 'resumed-editor-admission-v1', 'session': str(flow.controller.root),
        'profile': str(profile), 'restoration_sha256': sha(config['editor_resume']['restoration']),
        'plan_sha256': sha(flow.root/'plan.json'), 'generation': flow.config['catalog']['binding']['generation'],
        'edit_targets': flow.config['edit_targets'], 'artifacts': artifacts, 'baseline': baseline,
        'initial_basis': initial_basis, 'previous_artifacts': previous, 'startup_ids': startup_ids,
        'actual_calls': actual, 'read_recipe': recipe, 'argument_check': argument_check,
        'transition_wire_bytes': transition_bytes, 'native_envelope': native_envelope, **totals}


def verify_admission(controller, config):
    from structured_pass import editor_admission as editor, read_recipe
    record, flow = verify_restoration(config['editor_resume']['restoration'], historical=True)
    report = read(controller.root/'editor-resume-admission.json')
    require(report['schema'] == 'resumed-editor-admission-v1' and record['session'] == str(controller.root) and
            report['session'] == str(controller.root) and
            report['profile'] == str(Path(config['input_assembly']).parents[1]) and
            report['restoration_sha256'] == sha(config['editor_resume']['restoration']) and
            report['plan_sha256'] == sha(flow.root/'plan.json') and
            report['generation'] == controller.editor.state['pass_start_generation'] and
            report['edit_targets'] == flow.config['edit_targets'], 'PAIR_INPUTS_CHANGED')
    artifacts = editor_artifacts(controller, config, report['native_envelope'])
    require(artifacts == report['artifacts'], 'PAIR_INPUTS_CHANGED')
    recipe = flow.editor_recipe()
    require(recipe == report['read_recipe'] and report['argument_check'] ==
            read_recipe.verify(report['actual_calls'], recipe, artifacts['startup_inputs']), 'PAIR_INPUTS_CHANGED')
    state = flow.checked(historical=True)
    require(report['transition_wire_bytes'] == flow.transition_wire_bytes(state['editing'], flow.handoffs(state)) <=
            editor.CAPS['transition-index-and-receipt-wire-cap'], 'PAIR_INPUTS_CHANGED')
    totals = editor.bound_price(report['baseline'], report['actual_calls'], artifacts['budget'],
        report['initial_basis'], {key:artifacts[key] for key in report['previous_artifacts']}, report['previous_artifacts'])
    require(all(report[key] == value for key,value in totals.items()) and totals['price']['passed'], 'PAIR_INPUTS_CHANGED')
    require(config['tool_declaration_sha256'] == artifacts['native_declaration_sha256'], 'CODEX_TOOL_DECLARATION_CHANGED')
    return report


def bind(root, controller, investigators, editor, reviewer, files):
    require(not investigators, 'INVESTIGATION_PLAN_INVALID')
    left, right = editor['editor_resume'], reviewer['editor_resume']
    require(all(left[key] == right[key] for key in ('restoration', 'restoration_sha256')) and
            editor.get('pair_root') == reviewer.get('pair_root') == str(root), 'PAIR_PROFILE_MISMATCH')
    record, flow = verify_restoration(left['restoration'])
    require(record['session'] == str(controller.root), 'PAIR_PROFILE_MISMATCH')
    # Historical identities may name temporary originals; only their checked
    # persistent backing files are active launch dependencies.
    for original, path in source_pins(record['source']).items():
        retention.persistent(path)
        files[path] = record['source']['pins'][original]
    for row in record['audits'].values():
        retention.persistent(row['path'])
        files[row['path']] = row['sha256']
    if record['source'].get('retained_pins'):
        row = record['source']['retained_pins']
        files[row['path']] = row['sha256']
    verify_admission(controller, editor)
    import structured_reviewer_admission as review_price
    review_price.verify(controller, reviewer)
    for path in (Path(__file__).resolve(), Path(retention.__file__).resolve(), Path(left['restoration']), Path(left['allocation_decision']),
                 Path(right['allocation_decision']), Path(review_price.__file__),
                 controller.root/'editor-resume-admission.json',
                 controller.root/'reviewer-resume-admission.json', flow.root/'plan.json'):
        files[str(path)] = sha(path)
    return {'workflow': str(flow.root), 'investigators': [], 'editing_roles': EDITING_ROLES}


def verify(root, config, controller):
    expected = config['editor_resume']
    require(set(expected) == {'path', 'sha256'} and sha(expected['path']) == expected['sha256'],
            'PAIR_CONFIGURATION_CHANGED')
    record, flow = verify_restoration(expected['path'], historical=True)
    require(config['session_plan'] == {'workflow': str(flow.root), 'investigators': [],
                                     'editing_roles': EDITING_ROLES} and
            record['session'] == str(controller.root), 'INVESTIGATION_PLAN_INVALID')
    for role, profile in config['profiles'].items():
        prepared = read(Path(profile)/'launch.json')
        binding = prepared['editor_resume']
        require(binding['restoration'] == expected['path'] and
                binding['restoration_sha256'] == expected['sha256'] and
                prepared.get('pair_root') == str(root), 'PAIR_PROFILE_MISMATCH')
        effective_assembly(prepared, role)
    return record


def admit_editor(config):
    record, _ = verify_restoration(config['editor_resume']['path'], historical=True)
    return record['transition']


def investigate(root):
    """No investigator slot is manufactured or launched on the resumed path."""
    import structured_pair_launcher as pair
    config = pair.verify(root)
    pair.authority(Path(root), config)
    require(not config['session_plan']['investigators'], 'INVESTIGATION_PLAN_INVALID')
    return admit_editor(config)
