"""The actual two role assemblies must agree on out-of-envelope cleanup."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
import structured_envelope_task as policy
import structured_codex_client as codex
from structured_pass import subscription_client as claude
from structured_pass_inputs_test import setup_inputs
from structured_pass_fixture import prepare


class TaskTests(unittest.TestCase):
    def test_scope_replacement_preserves_unrelated_prose(self):
        old = 'Read the evidence. ' + policy.SCOPE_RULE + ' Preserve unknowns.'
        new = policy.apply(old)
        self.assertEqual(new, 'Read the evidence. ' + policy.REVISED_SCOPE_RULE + ' '
                         + policy.CLEANUP_RULE + ' Preserve unknowns.')
        for invalid in ('No frozen scope rule.', old + old, new):
            with self.assertRaisesRegex(ValueError, 'ENVELOPE_TASK_SCOPE_AMBIGUOUS'):
                policy.apply(invalid)

    def test_missing_or_changed_rule_is_refused_for_either_role(self):
        task = policy.apply(policy.SCOPE_RULE)
        prompts = {role:'Role introduction.\n'+task for role in ('implementer','reviewer')}
        self.assertTrue(policy.verify(task,prompts)['same_rule'])
        for role in prompts:
            for text in (policy.SCOPE_RULE, prompts[role].replace('kind=static','kind=runtime'),
                         prompts[role]+policy.SCOPE_RULE, prompts[role]+policy.CLEANUP_RULE):
                with self.subTest(role=role,text=text):
                    with self.assertRaisesRegex(ValueError,'ENVELOPE_TASK_RULE_MISSING'):
                        policy.verify(task,{**prompts,role:text})
        with self.assertRaisesRegex(ValueError,'ENVELOPE_TASK_ROLES_MISSING'):
            policy.verify(task,{'implementer':prompts['implementer']})

    @unittest.skipUnless(os.environ.get('STRUCTURED_PASS_XASM'), 'pinned producer required')
    def test_real_adapters_deliver_the_same_rule_with_no_service_change(self):
        (ROOT/'tmp').mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT/'tmp',prefix='envelope-task-') as folder:
            root=Path(folder)
            corridor=prepare(root,declared_setup=lambda r,repo:setup_inputs(r,repo,False,True))
            state_before=(corridor.root/'editor/state.json').read_bytes()
            task=policy.apply('Complete the authorized corridor. '+policy.SCOPE_RULE)
            prompts=root/'prompts';prompts.mkdir()
            for role in ('implementer','reviewer'):
                (prompts/(role+'.md')).write_text('Use only the facts bridge.\n')
            client=root/'fake-client';client.write_text('#!/bin/sh\necho offline-fixture\n');client.chmod(0o755)
            (root/'codex-code-mode-host').write_text('fixture')
            reviewer=claude.prepare(root/'reviewer',corridor.root,prompts,model='fixture',effort='high',
                client=client,interpreter=sys.executable,heavy_lock=root/'lock',task=task)
            self.addCleanup(shutil.rmtree,Path(reviewer['roles']['reviewer']['workspace']).parent)
            with tempfile.TemporaryDirectory(prefix='envelope-client-') as external:
                implementer=Path(external)/'implementer'
                codex.prepare(implementer,session=corridor.root,prompt=prompts/'implementer.md',
                    model='fixture',effort='high',client=client,interpreter=sys.executable,
                    service_root=ROOT,heavy_lock=root/'lock',message=task)
                delivered={'implementer':(implementer/'prompt.md').read_text(),
                    'reviewer':Path(reviewer['roles']['reviewer']['prompt']).read_text()}
                self.assertTrue(policy.verify(task,delivered)['same_rule'])
                for text in delivered.values():
                    self.assertIn('neighbouring bits of packed flags',text)
                    self.assertIn('label localization and stale-comment sweeps',text)
                    self.assertIn('rather than stopping the pass or becoming a review finding',text)
                self.assertEqual((implementer/'message.txt').read_text(),task)
            self.assertEqual((corridor.root/'editor/state.json').read_bytes(),state_before)


if __name__ == '__main__':
    unittest.main()
