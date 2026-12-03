"""Content refusals through real role dispatch, including pre-mutation recovery."""
import copy
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import structured_pass_pagination_test as pagination
import structured_pass_fixture as fixture
import structured_pass_localization_test as local
from structured_pass import bridge, edit_contract, producer

ROOT=Path(__file__).resolve().parents[1]


def call(controller, role, operation, arguments):
    request={'id':1,'method':'tools/call','params':{'name':'operation',
        'arguments':{'operation':operation,'arguments':arguments}}}
    output=io.StringIO()
    with patch('structured_pass.launcher.Corridor',return_value=controller):
        bridge.mcp(controller.root,role,'corridor',input_stream=io.StringIO(json.dumps(request)+'\n'),
                   output_stream=output)
    return json.loads(json.loads(output.getvalue())['result']['content'][0]['text'])


class SubmissionTests(unittest.TestCase):
    setUpClass=classmethod(pagination.PaginationTests.setUpClass.__func__)
    call=classmethod(pagination.PaginationTests.call.__func__)

    def assert_correctable(self,result,field):
        self.assertEqual(result.get('error_class'),'correctable',result)
        self.assertIn(field,result['details']['field'])
        self.assertTrue(set(result['details'])-{'field'})

    def test_verdict_content_and_lookup_recover_without_history_changes(self):
        before=self.c.status('reviewer')['handoff']
        for operation in ('approve','request-changes'):
            spec=edit_contract.reference()['arguments']['reviewer'][operation]['values']['report']
            expected=spec['required_line']
            for report in ('Synthetic review.\n\n## Learning Candidates\n\n_None._',
                           'x'*65537):
                with self.subTest(operation=operation,report_bytes=len(report)):
                    result=self.call('reviewer',operation,{'ticket':self.ticket,'report':report})
                    self.assert_correctable(result,'report')
            result=self.call('reviewer',operation,{'ticket':'E-mistyped',
                'report':expected+'\n\n## Learning Candidates\n\n_None._'})
            self.assert_correctable(result,'ticket')
        self.assertEqual(self.c.status('reviewer')['handoff'],before)

    def test_scorecard_unknown_and_wrapper_fields_are_correctable(self):
        for cid in (None,self.cid):
            for key in ('summary','verify','docs_check','rework_items'):
                with self.subTest(candidate=cid,field=key):
                    ops=fixture.closeout_ops(self.c,self.g)
                    ops[0]['fields'][key]='Synthetic submitted value'
                    args={'generation':self.g,'operations':ops}
                    if cid is not None:args['cid']=cid
                    before=self.c.editor.state_path.read_bytes()
                    result=self.call('editor','preview',args)
                    self.assert_correctable(result,'fields')
                    self.assertEqual(result['details']['expected']['allowed'],['focus','notes'])
                    self.assertNotIn('Synthetic submitted value',json.dumps(result))
                    self.assertEqual(self.c.editor.state_path.read_bytes(),before)
        corrected=self.call('editor','preview',{'generation':self.g,
            'operations':fixture.closeout_ops(self.c,self.g)})
        self.assertIn('preview_digest',corrected)

    def test_preview_and_amendment_content_fail_before_state_changes(self):
        m=self.c.editor.model(self.g)
        n=next(iter(m.instructions));record=m.statement(n)
        bad=[{'kind':'delete_declaration','declaration_id':m.ids[n],
              'preimage':record['preimage_sha256'],'reason':'Wrong record kind'},
             {'kind':'replace_expression','expression_id':m.ids[n],
              'preimage':record['preimage_sha256'],'expression':{'integer':1},'reason':'Wrong record kind'},
             {'kind':'localize','declaration_id':m.ids[n],'scope_id':m.ids[m.declarations['Entry']],
              'preimage':record['preimage_sha256'],'new_name':'@@sample','reason':'Wrong declaration kind'}]
        for cid in (None,self.cid):
            for op in bad:
                with self.subTest(candidate=cid,kind=op['kind']):
                    args={'generation':self.g,'operations':[op,*fixture.closeout_ops(self.c,self.g)]}
                    if cid is not None:args['cid']=cid
                    before=self.c.editor.state_path.read_bytes()
                    result=self.call('editor','preview',args)
                    self.assert_correctable(result,'operations[]')
                    self.assertEqual(self.c.editor.state_path.read_bytes(),before)

    def test_boundary_submissions_remain_terminal_without_mutation(self):
        info=self.c.editor.documents(self.g)
        operations=[{'kind':'document_delete','path':'projects/sample/docs/reverse_engineering/MEMORY_MAP.md',
                     'preimage':'0'*64,'reason':'Canonical document'},
                    {'kind':'document_write','path':'projects/sample/asm/sample.asm',
                     'preimage':'0'*64,'text':'forbidden','reason':'Source through document route'}]
        for op,code in zip(operations,('DOCUMENT_DELETE_CANONICAL_FORBIDDEN','DOCUMENT_PATH_FORBIDDEN')):
            before=self.c.editor.state_path.read_bytes()
            result=self.call('editor','preview',{'generation':self.g,
                'operations':[op,*fixture.closeout_ops(self.c,self.g)]})
            self.assertEqual((result.get('error'),result.get('error_class')),(code,'terminal'),result)
            self.assertEqual(self.c.editor.state_path.read_bytes(),before)

    def test_checkpoint_content_names_non_citable_fixed_input(self):
        claim={'id':'sample','kind':'positive','subject':'Synthetic claim','statement':'A proposed claim',
               'confidence':'proven','citations':[{'input_id':'investigation-assignment','sha256':'0'*64,
                 'start':0,'end':1}],'contrary':[],'searched_sets':[],'unknowns':''}
        before=json.loads((self.flow.root/'state.json').read_bytes())['sessions']['first']['staged']
        result=self.call('investigator','checkpoint',{'generation':self.ig,'claims':[claim],'decisions':[]})
        self.assert_correctable(result,'input_id')
        self.assertEqual(result['details']['value'],'investigation-assignment')
        self.assertNotIn('investigation-assignment',result['details']['accepted_values'])
        self.assertEqual(json.loads((self.flow.root/'state.json').read_bytes())['sessions']['first']['staged'],before)

    def test_checkpoint_wire_refusal_through_real_bridge_is_correctable(self):
        claim={'id':'sample','kind':'unknown','subject':'Synthetic claim','statement':'Uncertain. '*8000,
               'confidence':'unknown','citations':[],'contrary':[],'searched_sets':[],'unknowns':'No proof yet.'}
        result=self.call('investigator','checkpoint',{'generation':self.ig,'claims':[claim],'decisions':[]})
        self.assert_correctable(result,'claims/decisions')
        self.assertEqual(result['details']['cap_bytes'],self.flow.config['checkpoint_caps']['first'])
        self.assertGreater(result['details']['measured_wire_bytes'],result['details']['cap_bytes'])

    def test_overlong_continuation_is_a_correctable_content_error_for_every_role(self):
        for profile in ('investigator','editor','reviewer'):
            with self.subTest(profile=profile):
                result=self.call(profile,'search',{'generation':self.ig if profile=='investigator' else self.g,
                    'query':{'kind':'catalogue'},'continuation':'x'*513})
                self.assert_correctable(result,'continuation')
                self.assertEqual(result['details']['expected']['maximum_characters'],512)


class LocalizationSubmissionTests(unittest.TestCase):
    def test_live_shape_scope_faults_recover_then_valid_preview_succeeds(self):
        if not os.environ.get('STRUCTURED_PASS_XASM'):self.skipTest('pinned assembler required')
        producer.EXE=Path(os.environ['STRUCTURED_PASS_XASM'])
        (ROOT/'tmp').mkdir(exist_ok=True)
        for mnemonic in (None,'JSR','JMP'):
            with self.subTest(mnemonic=mnemonic), tempfile.TemporaryDirectory(dir=ROOT/'tmp') as temp:
                text=local.TEXT if mnemonic is None else local.TEXT.replace(b'BNE Third\n',
                    ('BNE Third\n'+mnemonic+' First\n').encode())
                with patch('structured_pass_fixture.fixture',lambda root,**kw:local.fixture(root,text)):
                    c=fixture.prepare(Path(temp))
                g=c.editor.state['current'];m=c.editor.model(g);ops=local.operations(m)
                if mnemonic is None:
                    duplicate=copy.deepcopy(ops);duplicate[1]['new_name']=duplicate[0]['new_name']
                    cases=[ops[1:],duplicate]
                else:cases=[ops]
                for bad in cases:
                    before=c.editor.state_path.read_bytes()
                    result=call(c,'implementer','preview',{'generation':g,
                        'operations':[*bad,*fixture.closeout_ops(c,g)]})
                    self.assertEqual((result.get('error'),result.get('error_class')),
                                     ('SOURCE_EDIT_SCOPE','correctable'),result)
                    self.assertIn('operations[].',result['details']['field'])
                    self.assertIn('rule',result['details']['expected'])
                    self.assertEqual(c.editor.state_path.read_bytes(),before)
                if mnemonic is None:
                    operations=[*ops,local.ledger(m,ops,c.editor.state['generations'][g]['manifest'][c.editor.ledger]),
                                *fixture.closeout_ops(c,g)]
                    self.assertIn('preview_digest',call(c,'implementer','preview',{'generation':g,'operations':operations}))


if __name__=='__main__':unittest.main()
