"""Restore pre-edit evidence, never old client slots or authorization."""
import copy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
import structured_editor_resume as resume
from structured_pass import service
import structured_pass_investigation_workflow_test as workflow_tests
import structured_pass_fixture as fixture
from structured_pass_inputs_test import setup_inputs


class RestoreTests(unittest.TestCase):
    def setUp(self):
        case = workflow_tests.WorkflowTests('test_partial_restart_checked_union_then_real_editor_preview')
        case.setUp()
        self.addCleanup(case.doCleanups)
        self.case = case
        case.begin('first')
        case.deliver('first', case.records())
        case.finish('first')
        case.begin('second')
        case.finish('second')
        receipt = case.flow.admit_editor(case.audits)
        self.paths = [case.c.root/'session.json', case.c.editor.state_path,
                      case.flow.root/'plan.json', case.flow.root/'state.json']
        self.original = {p: p.read_bytes() for p in self.paths}
        self.evidence = {'session': str(case.c.root), 'workflow': str(case.flow.root),
            'store': case.c.config['store'], 'transition': receipt, 'audits': case.audits,
            'pins': {str(p): resume.sha(p) for p in self.paths}, 'consumed_invocations': 3}

    def restore(self):
        return resume.restore(self.case.root/'resumed', self.evidence)

    def test_restore_preserves_evidence_and_allows_a_new_preview(self):
        record = self.restore()
        verified, flow = resume.verify_restoration(self.case.root/'resumed/resume.json')
        self.assertEqual(verified, record)
        self.assertEqual(record['transition'], self.evidence['transition'])
        self.assertEqual(flow.config, self.case.flow.config)
        self.assertEqual(flow.editor_inputs(), self.case.flow.editor_inputs())
        self.assertEqual(flow.controller.editor.state['reader_hashes'], self.case.c.editor.state['reader_hashes'])
        self.assertEqual(flow.controller.editor.state['current'], self.case.g)
        self.assertNotEqual(flow.controller.root, self.case.c.root)
        self.assertEqual({p: p.read_bytes() for p in self.paths}, self.original)
        self.assertFalse((flow.controller.root/'authorization.json').exists())
        result = flow.controller.dispatch('preview', {'generation': self.case.g,
            'operations': fixture.rename_ops(flow.controller, self.case.g)}, 'implementer')
        self.assertIn('preview_digest', result)
        self.assertEqual({p: p.read_bytes() for p in self.paths}, self.original)

    def test_original_changes_refuse_before_copying(self):
        path = self.case.flow.root/'state.json'
        path.write_bytes(path.read_bytes()+b' ')
        with self.assertRaisesRegex(ValueError, 'PAIR_CONFIGURATION_CHANGED'):
            self.restore()
        self.assertFalse((self.case.root/'resumed').exists())

    def test_original_pin_changes_after_restoration_refuse(self):
        self.restore()
        path = self.case.c.root/'session.json'
        original = path.read_bytes()
        path.write_bytes(original+b' ')
        try:
            with self.assertRaisesRegex(ValueError, 'PAIR_CONFIGURATION_CHANGED'):
                resume.verify_restoration(self.case.root/'resumed/resume.json')
        finally:
            path.write_bytes(original)

    def test_retained_source_survives_purge_but_changed_copy_refuses(self):
        with tempfile.TemporaryDirectory(prefix='resume-old-native-') as temporary:
            original = Path(temporary)/'rollout.jsonl'
            original.write_text('Frozen native evidence\n')
            self.evidence['pins'][str(original)] = resume.sha(original)
            self.evidence = resume.retain_source(self.evidence, self.case.root/'kept')
        record = self.restore()
        path = self.case.root/'resumed/resume.json'
        resume.verify_restoration(path)
        index = resume.read(record['source']['retained_pins']['path'])
        backing = Path(index['files'][str(original)]['path'])
        data = backing.read_bytes()
        backing.write_bytes(data+b' ')
        with self.assertRaisesRegex(ValueError, 'PAIR_CONFIGURATION_CHANGED'):
            resume.verify_restoration(path)
        backing.write_bytes(data)
        resume.verify_restoration(path)

    def test_existing_candidate_is_not_an_editor_resume(self):
        with self.case.c.editor.transaction(write=True):
            self.case.c.editor.state['candidates']['probe'] = {'status': 'proposed'}
            self.case.c.editor.save()
        self.evidence['pins'][str(self.case.c.editor.state_path)] = resume.sha(self.case.c.editor.state_path)
        with self.assertRaisesRegex(ValueError, 'PAIR_RECOVERY_REQUIRED'):
            self.restore()

    def test_compaction_or_changed_native_output_voids_saved_coverage(self):
        for kind in ('compaction', 'output'):
            audits = copy.deepcopy(self.case.audits)
            if kind == 'compaction':
                audits['first']['last_compaction'] = 999
            else:
                audits['first']['calls'][0]['output'] = '{}'
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, 'INVESTIGATION_'):
                resume.transition(self.case.flow, audits)

    def test_restored_plan_and_audit_files_remain_pinned(self):
        record = self.restore()
        root = self.case.root/'resumed'
        for path in (root/'workflow/plan.json', Path(record['audits']['first']['path'])):
            data = path.read_bytes()
            path.write_bytes(data+b' ')
            try:
                with self.assertRaisesRegex(ValueError, 'INVESTIGATION_CHANGED'):
                    resume.verify_restoration(root/'resume.json')
            finally:
                path.write_bytes(data)
        resume.verify_restoration(root/'resume.json')


class EffectiveBudgetTests(unittest.TestCase):
    def setUp(self):
        if not os.environ.get('STRUCTURED_PASS_XASM'):
            self.skipTest('Pinned assembler required')
        prepared = fixture.prepare
        case = RestoreTests('test_restore_preserves_evidence_and_allows_a_new_preview')
        with patch.object(fixture, 'prepare', side_effect=lambda root: prepared(root,
                declared_setup=lambda r, repo: setup_inputs(r, repo, False, True))):
            case.setUp()
        self.addCleanup(case.doCleanups)
        self.case = case
        self.record = case.restore()
        self.restoration = case.case.root/'resumed/resume.json'
        self.controller = resume.Corridor(self.record['session'])
        self.root = case.case.root
        self.decision = self.root/'decision.json'
        resume.save(self.decision, {'decision':'approved', 'old_startup_tokens':60000,
                                    'new_startup_tokens':60500})
        self.external = tempfile.TemporaryDirectory(prefix='resume-client-')
        self.addCleanup(self.external.cleanup)
        self.profiles = Path(self.external.name)
        prompt = self.root/'prompts';prompt.mkdir()
        for role in ('implementer','reviewer'):
            (prompt/(role+'.md')).write_text('Use only the facts service.\n')
        client = self.root/'client';client.write_text('#!/bin/sh\necho fixture\n');client.chmod(0o755)
        (self.root/'codex-code-mode-host').write_text('fixture')
        import structured_codex_client as codex
        from structured_pass import subscription_client as claude
        codex.prepare(self.profiles/'editor', session=self.controller.root, prompt=prompt/'implementer.md',
            model='fixture', effort='high', client=client, interpreter=sys.executable, service_root=ROOT,
            heavy_lock=self.root/'lock', message='Finish the bounded task.', pair_root=self.profiles/'pair')
        result = claude.prepare(self.profiles/'reviewer', self.controller.root, prompt, model='fixture',
            effort='high', client=client, interpreter=sys.executable, heavy_lock=self.root/'lock',
            task='Finish the bounded task.', pair_root=self.profiles/'pair')
        self.addCleanup(shutil.rmtree,Path(result['roles']['reviewer']['workspace']).parent)

    def render(self, role):
        return resume.render(self.profiles/('editor' if role=='implementer' else role), role,
                             self.restoration, self.decision)

    def test_both_real_prompts_change_allocation_without_rebinding_inputs(self):
        from structured_pass import input_delivery
        from structured_pass.model import producer
        capture = self.controller.editor.model(self.case.case.g).capture
        before = {p.name:producer.sha(p) for p in capture.iterdir() if p.is_file()}
        for role, folder in [('implementer','editor'),('reviewer','reviewer')]:
            effective = self.render(role)
            config = resume.read(self.profiles/folder/'launch.json')
            assembly, _, prompt = resume.role_paths(config,role)
            self.assertEqual(input_delivery.verify(self.controller.root,assembly)['startup']['budget']['startup_tokens'],60000)
            self.assertEqual(effective['startup']['budget']['startup_tokens'],60500)
            self.assertEqual(effective['startup']['budget']['margin_tokens'],25840)
            self.assertEqual(effective['startup']['budget']['lifecycle_tokens'],48000)
            self.assertIn('60500 tokens',prompt.read_text())
            self.assertNotIn('60000 tokens',prompt.read_text())
            self.assertEqual(resume.effective_assembly(config,role),effective)
        self.assertEqual(before,{p.name:producer.sha(p) for p in capture.iterdir() if p.is_file()})

    def test_changed_decision_or_inflated_rendered_allowance_refuses(self):
        self.render('implementer')
        config = resume.read(self.profiles/'editor/launch.json')
        original = self.decision.read_bytes()
        self.decision.write_bytes(original+b' ')
        with self.assertRaisesRegex(ValueError,'PAIR_CONFIGURATION_CHANGED'):
            resume.effective_assembly(config,'implementer')
        self.decision.write_bytes(original)
        altered = copy.deepcopy(config)
        altered['editor_resume']['budget']['response_bytes'] += 1
        with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
            resume.effective_assembly(altered,'implementer')
        prompt = self.profiles/'editor/prompt.md'
        prompt.write_text(prompt.read_text().replace('60500 tokens','60000 tokens'))
        with self.assertRaisesRegex(ValueError,'PAIR_TASK_CHANGED'):
            resume.effective_assembly(config,'implementer')

    def test_no_budget_rewrite_after_a_client_slot_is_used(self):
        state = self.profiles/'editor/state.json'
        value = resume.read(state);value['runs'] = [{'status':'finished'}];resume.save(state,value)
        with self.assertRaisesRegex(ValueError,'PAIR_PROFILES_NOT_FRESH'):
            self.render('implementer')

    def test_reviewer_policy_does_not_change_editor_budget(self):
        editor = self.render('implementer')
        policy = self.root/'reviewer-policy.json'
        resume.save(policy,{'decision':'approved','reviewer_budget':{
            'window_tokens':1000000,'startup_tokens':85000,'margin_tokens':100000,
            'lifecycle_tokens':48000,'bytes_per_1000_tokens':2580}})
        reviewer = resume.render(self.profiles/'reviewer','reviewer',self.restoration,policy)
        self.assertEqual(reviewer['startup']['budget']['window_tokens'],1000000)
        self.assertEqual(editor['startup']['budget']['window_tokens'],258400)
        self.assertEqual(editor,resume.effective_assembly(
            resume.read(self.profiles/'editor/launch.json'),'implementer'))
        with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
            resume.budget_from_decision(editor['startup'],resume.read(policy),'implementer')

    def test_fresh_reviewer_workspace_is_persistent_and_keeps_media(self):
        from structured_pass import subscription_client as claude
        import structured_retention as retention
        with tempfile.TemporaryDirectory(dir=Path.home(),prefix='nesrev-resume-test-') as directory:
            profile=Path(directory)/'reviewer'
            before=claude.prepare(profile,self.controller.root,self.root/'prompts',model='fixture',
                effort='high',client=self.root/'client',interpreter=sys.executable,
                heavy_lock=self.root/'lock',task='Finish the bounded task.')
            self.addCleanup(shutil.rmtree,Path(before['roles']['reviewer']['workspace']).parent)
            after=resume.persist_reviewer_workspace(profile)
            for role,row in after['roles'].items():
                retention.persistent(row['workspace'])
                self.assertEqual(sorted(row['media'].values()), sorted(before['roles'][role]['media'].values()))
                for name,expected in row['media'].items():self.assertEqual(resume.sha(name),expected)
                self.assertEqual(set(resume.read(Path(row['settings']).with_name('policy.json'))['reads']),set(row['media']))
                self.assertNotIn(before['roles'][role]['workspace'],Path(row['prompt']).read_text())
            self.assertFalse(resume.read(profile/'budget.json')['authorized'])
            used=resume.read(profile/'budget.json');used['runs']=[{'finished':True}]
            resume.save(profile/'budget.json',used)
            with self.assertRaisesRegex(ValueError,'PAIR_PROFILES_NOT_FRESH'):
                resume.persist_reviewer_workspace(profile)


class PairResumeTests(unittest.TestCase):
    def setUp(self):
        import structured_codex_client as codex
        import structured_pair_launcher as pair
        from structured_pass import editor_admission as admission, corridor_capacity as capacity, declared_inputs
        case = EffectiveBudgetTests('test_both_real_prompts_change_allocation_without_rebinding_inputs')
        case.setUp();self.addCleanup(case.doCleanups)
        self.case = case
        for role in ('implementer','reviewer'):case.render(role)
        self.editor = resume.read(case.profiles/'editor/launch.json')
        self.reviewer = resume.read(case.profiles/'reviewer/launch.json')
        _, flow = resume.verify_restoration(case.restoration)
        catalog = declared_inputs.load(case.controller.editor.model(case.case.case.g).capture)
        ids = ['operation-reference','guidance-startup']+[
            row['id'] for row in catalog['items'] if row['kind'] in ('reference_text','intake_receipt','reference_decision')]
        calls = admission.measure(flow, ids)
        envelope = resume.read(ROOT/'tests/fixtures/codex_tool_declaration.json')
        artifacts = resume.editor_artifacts(case.controller, self.editor, envelope)
        pricing = {'initial_tokens':12678,'overhead_bytes':36751,'overhead_request_bytes':1088}
        base_calls = calls+[{'job':name,'operation':'input','arguments':{},'wire_bytes':size,'reservation':True}
                           for name,size in admission.CAPS.items()]
        baseline = {'charges':admission.CAPS,'calls':base_calls,'pricing':pricing,
                    'price':capacity.price(base_calls,artifacts['budget'],**pricing)}
        previous = {key:artifacts[key] for key in ('instructions','message','native_declaration')}
        report = resume.bind_admission(case.profiles/'editor',baseline,
            {'initial_tokens':7800,'framing_tokens':2000,'declaration_bytes':256},previous,ids,envelope)
        self.assertTrue(report['price']['passed'])
        resume.save(case.controller.root/'editor-resume-admission.json',report)
        import structured_reviewer_admission as reviewer_admission
        reviewer_report = reviewer_admission.bind(self.reviewer,flow,report)
        self.assertTrue(reviewer_report['price']['passed'])
        resume.save(case.controller.root/'reviewer-resume-admission.json',reviewer_report)
        self.task = case.root/'task.txt';self.task.write_text('Finish the bounded task.')
        for target,value in ((pair.platform.system,'Darwin'),(pair.platform.machine,'arm64')):
            name = 'system' if value == 'Darwin' else 'machine'
            active = patch.object(pair.platform,name,return_value=value);active.start();self.addCleanup(active.stop)
        self.pair = case.profiles/'pair'
        self.target = case.root/'application-target'
        base = case.controller.editor.state['generations'][case.controller.editor.state['pass_start_generation']]['checkout']
        fixture.git(case.root,'clone','-q',base,str(self.target))
        fixture.git(self.target,'checkout','-q','-b','projects')
        reference = case.controller.editor.reference
        (self.target/reference).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(Path(base)/reference,self.target/reference)
        fixture.git(self.target,'config','user.name','Fixture')
        fixture.git(self.target,'config','user.email','fixture@example.invalid')
        self.config = pair.prepare(self.pair,case.controller.root,case.profiles/'editor',
                                   case.profiles/'reviewer',self.task,application_repo=self.target)
        codex.check_initial_editor(resume.read(case.profiles/'editor/launch.json'))

    def test_new_pair_has_only_editing_slots_and_needs_a_new_grant(self):
        import structured_pair_launcher as pair
        from structured_pass import session_slots
        pair.verify(self.pair)
        self.assertEqual(self.config['session_plan']['investigators'],[])
        self.assertEqual([row['role'] for row in session_slots.entries(self.config)],resume.EDITING_ROLES)
        self.assertEqual(resume.read(self.pair/'state.json'),{'turns':[],'stop':None})
        self.assertEqual(resume.read(self.case.restoration)['source']['consumed_invocations'],3)
        with self.assertRaisesRegex(ValueError,'INFERENCE_NOT_AUTHORIZED'):
            pair.authority(self.pair,self.config)

    def test_pair_and_initial_client_both_require_the_resume_price_gate(self):
        import structured_codex_client as codex
        import structured_pair_launcher as pair
        with patch.object(resume,'verify_admission',side_effect=ValueError('PAIR_INPUTS_CHANGED')) as gate:
            with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
                pair.check_inputs(self.case.controller,self.editor,self.reviewer,self.task.read_bytes())
            with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
                codex.check_initial_editor(self.editor)
            self.assertEqual(gate.call_count,2)
        altered = copy.deepcopy(self.reviewer);del altered['editor_resume']
        with self.assertRaisesRegex(ValueError,'PAIR_PROFILE_MISMATCH'):
            pair.check_inputs(self.case.controller,self.editor,altered,self.task.read_bytes())

    def test_restored_pair_applies_only_after_full_service_closeout(self):
        import structured_pair_launcher as pair
        from structured_pass import application
        proof = self.case.root/'offline-proof.json';resume.save(proof,{'synthetic':True,'native_invocations':0})
        evidence = {name:{'path':str(proof),'sha256':resume.sha(proof)}
                    for name in ('access_preflight','transition_review')}
        pair.authorize(self.pair,owner_message='Synthetic test; no native invocation',
            deadline=time.time()+120,invocations=5,responses=5,turn_seconds=30,
            purpose='pilot_takeover',evidence=evidence,apply=True)
        c = self.case.controller;generation = c.editor.state['current']
        preview = c.dispatch('preview',{'generation':generation,
            'operations':fixture.rename_ops(c,generation)},'implementer')
        candidate = c.dispatch('confirm',{'generation':generation,'preview_digest':preview['preview_digest']},'implementer')['candidate']
        self.assertEqual(c.dispatch('validate',{'cid':candidate},'implementer')['status'],'validated')
        c.dispatch('publish',{'cid':candidate},'implementer')
        ticket = c.status('reviewer')['ticket']
        import structured_reviewer_admission as reviewer_admission
        status = c.status('reviewer')
        with self.assertRaisesRegex(ValueError,'STALE_GENERATION'):
            c.dispatch('input',{'generation':status['generation'],'input_id':'investigation-edit-targets'},'reviewer')
        self.assertIn('do not request the pre-edit investigation-edit-targets input',
            Path(self.reviewer['roles']['reviewer']['prompt']).read_text())
        transition=c.dispatch('input',{'generation':status['generation'],
            'input_id':'investigation-transition'},'reviewer')
        self.assertIn('coverage_sha256',transition['text'])
        measured = reviewer_admission.before_turn(self.pair,self.config,{'turns':[]},status)
        self.assertTrue(measured['actual']['passed'])
        self.assertEqual(measured['published_edges'],1)
        actual_price = reviewer_admission.price
        def refuse_actual(calls, report):
            result = actual_price(calls,report)
            if any(row['job']=='published-review' for row in calls):result['passed']=False
            return result
        with patch.object(reviewer_admission,'price',side_effect=refuse_actual),\
                self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
            reviewer_admission.before_turn(self.pair,self.config,{'turns':[]},status)
        c.dispatch('approve',{'ticket':ticket,
            'report':'Verdict: APPROVED\n\nSynthetic lifecycle only.\n\n## Learning Candidates\n\n_None._\n'},'reviewer')
        c.dispatch('closeout',{},'implementer')
        state = resume.read(self.pair/'state.json');state['stop']='closed';resume.save(self.pair/'state.json',state)
        expected = application.apply(c.root,self.target,commit=False)
        launch = self.pair/'launch.json';original = launch.read_bytes();changed = json.loads(original)
        changed['session_plan']['editing_roles'] = [];resume.save(launch,changed)
        with patch.object(pair,'supervise',side_effect=AssertionError('Application started')):
            with self.assertRaisesRegex(ValueError,'INVESTIGATION_PLAN_INVALID'):
                pair.apply_closed(self.pair)
        launch.write_bytes(original)
        with patch.object(pair,'heavy_argv',side_effect=lambda root,config,command:command),\
                patch.dict(os.environ,{'GIT_CONFIG_GLOBAL':os.devnull,'GIT_CONFIG_NOSYSTEM':'1'}):
            applied = pair.apply_closed(self.pair)
        self.assertEqual(applied['status'],'committed')
        self.assertEqual(applied['paths'],expected['paths'])
        self.assertEqual(fixture.git(self.target,'rev-parse','HEAD'),applied['commit'])
        for path,digest in expected['paths'].items():
            self.assertEqual(resume.sha(self.target/path) if (self.target/path).exists() else None,digest)
        self.assertEqual(resume.read(self.case.profiles/'editor/state.json')['runs'],[])
        self.assertEqual(resume.read(self.case.profiles/'reviewer/budget.json')['runs'],[])

    def test_reviewer_projection_must_keep_both_rounds_and_recipe(self):
        import structured_reviewer_admission as reviewer_admission
        report_path=self.case.controller.root/'reviewer-resume-admission.json'
        report=resume.read(report_path)
        self.assertEqual({c['job'] for c in report['review_calls']},
            {'review-round-1','review-round-2','review-round-1-metadata','review-round-2-metadata'})
        report['review_calls']=[c for c in report['review_calls'] if c['job']!='review-round-2']
        resume.save(report_path,report)
        with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
            reviewer_admission.verify(self.case.controller,self.reviewer)

    def test_reviewer_cannot_reprice_an_incomplete_startup(self):
        import structured_reviewer_admission as reviewer_admission
        path=self.case.controller.root/'reviewer-resume-admission.json'
        report=resume.read(path)
        del report['base_calls'][1]
        report['price']=reviewer_admission.price(report['base_calls']+report['review_calls'],report)
        self.assertTrue(report['price']['passed'])
        resume.save(path,report)
        with self.assertRaisesRegex(ValueError,'PAIR_INPUTS_CHANGED'):
            reviewer_admission.verify(self.case.controller,self.reviewer)

    def test_review_reprice_keeps_the_first_edge_after_rework(self):
        import structured_reviewer_admission as reviewer_admission
        c=self.case.controller
        def publish(operations):
            generation=c.editor.state['current']
            preview=c.dispatch('preview',{'generation':generation,'operations':operations},'implementer')
            cid=c.dispatch('confirm',{'generation':generation,'preview_digest':preview['preview_digest']},'implementer')['candidate']
            self.assertEqual(c.dispatch('validate',{'cid':cid},'implementer')['status'],'validated')
            c.dispatch('publish',{'cid':cid},'implementer')
        publish(fixture.rename_ops(c,c.editor.state['current']))
        first=c.status('reviewer')
        initial=reviewer_admission.before_turn(self.pair,self.config,{'turns':[]},first)
        self.assertTrue(initial['future_round_reserved'])
        c.dispatch('request-changes',{'ticket':first['ticket'],
            'report':'Verdict: CHANGES_REQUESTED\n\nClarify the fixture notes.\n\n## Learning Candidates\n\n_None._\n'},'reviewer')
        c.dispatch('start_chain',{'generation':c.editor.state['current']},'implementer')
        publish(fixture.closeout_ops(c,c.editor.state['current'],notes='Clarified fixture notes.'))
        c.dispatch('reready',{'response':'Notes clarified.\n\n## Learning Candidates\n\n_None._\n'},'implementer')
        second=c.status('reviewer')
        measured=reviewer_admission.before_turn(self.pair,self.config,
            {'turns':[{'role':'reviewer','before':first}]},second)
        self.assertEqual(measured['published_edges'],2)
        self.assertFalse(measured['future_round_reserved'])
        self.assertTrue(measured['actual']['passed'])


if __name__ == '__main__':
    unittest.main()
