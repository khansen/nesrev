"""Every terminal site in submission owners needs a reviewed stop disposition.

This deliberately includes constructor, coordinator and certification checks:
they are dependencies of offered requests, even when not caller-correctable.
It is a static inventory guard, complemented by the real-dispatch content tests;
it is not a proof that arbitrary Python exceptions cannot occur.
"""
import ast
from collections import Counter
import json
from pathlib import Path
import re
import sys
import unittest

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from structured_pass import error_policy, operation_contract, edit_contract, service

MODULES=('investigation','investigation_service','investigation_workflow','source_edits',
    'rename_service','artifact_edits','authored_documents','mixed_documents','verdict_bridge',
    'structured_handoff','learning','launcher','service','model','producer','current_project',
    'publication','window_coverage','durable_artifact','wire_schema','gate_environment','paging','bridge',
    'retained_service','evidence_views','review_pages','search','navigation','ram_evidence',
    'declared_inputs','analogue_inputs','verification_policy','ownership','edit_records','input_delivery',
    'hybrid_facts','hybrid_service','hybrid_interface','hybrid_jobs')
POLICY=ROOT/'docs/structured-pass/SUBMISSION_REFUSALS.json'
FALLBACK_CODES={'INTERNAL_SERVICE_ERROR'}


def terminal_sites(sources):
    sites=Counter()
    for module,source in sources.items():
        tree=ast.parse(source)
        defaults={}
        for node in tree.body:
            if isinstance(node,ast.FunctionDef) and node.name=='require':
                for arg,value in zip(node.args.args[-len(node.args.defaults):],node.args.defaults):
                    if arg.arg=='code' and isinstance(value,ast.Constant):defaults['require']=value.value
        class Visitor(ast.NodeVisitor):
            scope=[]
            def visit_FunctionDef(self,node):
                self.scope.append(node.name);self.generic_visit(node);self.scope.pop()
            visit_AsyncFunctionDef=visit_FunctionDef
            def visit_ClassDef(self,node):
                self.scope.append(node.name);self.generic_visit(node);self.scope.pop()
            def visit_Call(self,node):
                name=ast.unparse(node.func).rsplit('.',1)[-1];codes=[]
                if name=='require':
                    expr=node.args[1] if len(node.args)>1 else next((k.value for k in node.keywords if k.arg=='code'),None)
                    if expr is None and name in defaults:codes=[defaults[name]]
                elif name in ('ValueError','ServiceError','ProducerRejected') and node.args:expr=node.args[0]
                elif name=='refuse' and len(node.args)>1:expr=node.args[1]
                else:expr=None
                if expr is not None:
                    codes=[n.value for n in ast.walk(expr) if isinstance(n,ast.Constant)
                        and isinstance(n.value,str) and re.fullmatch('[A-Z][A-Z0-9_]*',n.value)]
                for code in codes:
                    if error_policy.classify(code)=='terminal':
                        sites[(module,'.'.join(self.scope),code)]+=1
                self.generic_visit(node)
        Visitor().visit(tree)
    return sites


def verify(sources,policy):
    actual=terminal_sites(sources)
    expected=Counter({(r['module'],r['function'],r['code']):r['count'] for r in policy['sites']})
    if actual!=expected:raise AssertionError({'unclassified':list((actual-expected).elements()),
                                           'obsolete':list((expected-actual).elements())})
    for code in {key[2] for key in actual}|FALLBACK_CODES:
        disposition=policy['codes'][code]
        assert disposition['reason'] and disposition['rule_source'] and disposition['category']
    assert set(policy['codes'])=={key[2] for key in actual}|FALLBACK_CODES


class SubmissionPolicyTests(unittest.TestCase):
    def setUp(self):
        self.sources={m:(ROOT/'scripts/structured_pass'/f'{m}.py').read_text() for m in MODULES}
        self.policy=json.loads(POLICY.read_bytes())

    def test_all_terminal_sites_have_a_disposition_and_offered_operations_are_covered(self):
        verify(self.sources,self.policy)
        self.assertIn(service.public_error_code(RuntimeError('unexpected')),FALLBACK_CODES)
        self.assertTrue(all(error_policy.classify(code)=='terminal' for code in FALLBACK_CODES))
        actual={profile:operation_contract.offered(role,mode) for profile,role,mode in (
            ('investigator','implementer','investigation'),('editor','implementer','corridor'),
            ('reviewer','reviewer','corridor'))}
        from structured_pass.hybrid_interface import offered
        actual.update({f'hybrid-{role}':offered(role) for role in ('implementer','reviewer')})
        self.assertEqual(actual,self.policy['offered_operations'])
        self.assertTrue({m.__name__.split('.')[-1] for m in edit_contract.owners()}<=set(MODULES))
        for category,rule in self.policy['delivered_rules'].items():
            self.assertIn(rule,json.dumps(edit_contract.reference()))

    def test_new_code_or_new_site_of_existing_code_cannot_silently_become_terminal(self):
        for code in ('NEW_SUBMISSION_FAILURE','SOURCE_EDIT_SCOPE'):
            sources={**self.sources,'source_edits':self.sources['source_edits']+
                '\ndef unchecked_submission(value):\n    require(value, '+repr(code)+')\n'}
            with self.subTest(code=code),self.assertRaises(AssertionError):verify(sources,self.policy)


if __name__=='__main__':unittest.main()
