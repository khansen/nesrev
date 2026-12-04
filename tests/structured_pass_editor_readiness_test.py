"""Requests can use authored values or witnessed responses, never fixture internals."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import unittest
import csv
import io
import tempfile
from types import SimpleNamespace
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'scripts'))
from structured_pass import bridge, edit_contract
from structured_readiness_contract import Contract, Source, Refusal, encode_request, decode_request
from structured_editor_readiness import Budget, Client, Transport
from structured_readiness_obligations import bind, verify_text, RULES
import structured_editor_resume as resume


def delivered_contract(role='implementer'):
    client=Contract(bridge.tool_listing(role),role)
    data=edit_contract.text();text=data.decode()
    page=client.record({'id':'operation-reference','generation':'G-fixture',
        'offset':0,'next_offset':None,'total_characters':len(text),
        'sha256':hashlib.sha256(data).hexdigest(),'text':text},{'operation':'input'})
    client.assemble_input([page])
    return client


class InformationRulesTests(unittest.TestCase):
    def setUp(self):
        self.client=delivered_contract()
        self.receipt=self.client.record({'generation':'G-fixture','key':'0x0005','hash':'a'*64},
                                       {'operation':'evidence'})

    def raw_update(self):
        ref=lambda key:Source(self.receipt,(key,))
        return {'generation':ref('generation'),'operations':[{
            'kind':'raw_ram_judgments','preimage':ref('hash'),'reason':'Record the unresolved owner.',
            'changes':[{'key':ref('key'),'preimage':ref('hash'),
                        'fields':{'status':'deferred','notes':'Owner remains unresolved.'}}]}]}

    def test_nested_inventory_id_must_be_from_delivered_response(self):
        args=self.raw_update()
        resolved,proof=self.client.request('preview',args)
        self.assertEqual(resolved['operations'][0]['changes'][0]['key'],'0x0005')
        self.assertTrue(any(p['field'].endswith('.key') and p['mode']=='source' for p in proof))
        args['operations'][0]['changes'][0]['key']='0x0005'
        with self.assertRaisesRegex(Refusal,'READINESS_SOURCE_NOT_DELIVERED'):
            self.client.request('preview',args)

    def test_forged_future_cross_role_and_changed_receipts_are_refused(self):
        for source in (Source(999,('generation',)),Source(self.receipt,('missing',))):
            with self.subTest(source=source),self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
                self.client.request('status',{})
                self.client.value(source)
        other=delivered_contract('reviewer')
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            other.value(Source(self.receipt,('generation',)))
        self.client.responses[self.receipt]['key']='0x0006'
        with self.assertRaisesRegex(Refusal,'RESPONSE_CHANGED'):
            self.client.request('preview',self.raw_update())

    def test_missing_nested_classification_and_extra_keys_refuse(self):
        args=self.raw_update();args['operations'][0]['changes'][0]['unexpected']='value'
        with self.assertRaisesRegex(Refusal,'ARGUMENT_SHAPE'):
            self.client.request('preview',args)
        del self.client.reference['types']['raw_ram_change']['preimage']
        with self.assertRaisesRegex(Refusal,'UNCLASSIFIED_FIELD'):
            self.client.request('preview',self.raw_update())

    def test_incomplete_or_altered_contract_pages_do_not_grant_authoring(self):
        client=Contract(bridge.tool_listing('implementer'),'implementer')
        with self.assertRaisesRegex(Refusal,'REFERENCE_REQUIRED'):
            client.request('preview',{'generation':'G-fixture','operations':[]})
        p=client.record({'id':'operation-reference','generation':'G-fixture',
            'offset':0,'next_offset':1,'total_characters':1,'sha256':'a'*64,'text':'{'},{})
        with self.assertRaisesRegex(Refusal,'INPUT_INCOMPLETE'):
            client.assemble_input([p])

    def test_scalar_appearance_does_not_allow_literal_preimages(self):
        args=self.raw_update();args['operations'][0]['preimage']='a'*64
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            self.client.request('preview',args)

    def test_authored_new_reference_requires_the_delivered_contract_and_same_batch(self):
        source=Source(self.receipt,('key',));preimage=Source(self.receipt,('hash',))
        arguments={'generation':Source(self.receipt,('generation',)),'operations':[
            {'kind':'declare','reason':'Fixture declaration','anchor_id':source,'preimage':preimage,
             'name':'Value','declaration_kind':'equ','expression':{'integer':1}},
            {'kind':'replace_expression','reason':'Fixture operand','expression_id':source,'preimage':preimage,
             'expression':{'declaration_id':'new:Value'}}]}
        self.client.request('preview',arguments)
        missing=copy.deepcopy(arguments);missing['operations']=missing['operations'][1:]
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            self.client.request('preview',missing)
        self.client.reference['types']['source_expression']['declaration_id']={
            'source':'bound declaration record ID, or new:<name> declared in this same batch'}
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            self.client.request('preview',arguments)

    def test_saved_request_cannot_turn_an_unreceived_identity_into_a_source(self):
        arguments=self.raw_update()
        self.assertEqual(self.client.request('preview',decode_request(encode_request(arguments))),
                         self.client.request('preview',arguments))
        encoded=encode_request(arguments)
        encoded[1]['generation']=['source',999,['generation']]
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            self.client.request('preview',decode_request(encoded))

    def test_raw_transport_cannot_bypass_the_information_guard(self):
        transport=Transport.__new__(Transport);transport.contract=self.client
        with self.assertRaisesRegex(Refusal,'UNCHECKED_DISPATCH'):
            transport.rpc('tools/call',{'name':'operation','arguments':{}})
        arguments=self.raw_update();arguments['generation']='G-fixture'
        with self.assertRaisesRegex(Refusal,'SOURCE_NOT_DELIVERED'):
            transport.rpc('tools/call',{},checked=('preview',arguments))


class BudgetTests(unittest.TestCase):
    def budget(self, allowance=263314):
        return Budget(allowance,{'ownership':'evidence','inventory':'lifecycle'})

    def test_pages_count_once_but_selector_or_limit_changes_count_again(self):
        budget=self.budget()
        for offset in range(20):
            args={'generation':'G','view':'source','symbol':'Entry','limit':128,'offset':offset}
            q=budget.before('ownership','navigate',args)
            budget.after('ownership',q,100,1000)
        self.assertEqual(budget.report()['questions']['ownership']['logical_requests'],1)
        for n in range(7):
            q=budget.before('ownership','navigate',{'symbol':str(n)})
            budget.after('ownership',q,100,100)
        with self.assertRaisesRegex(Refusal,'REQUEST_LIMIT'):
            budget.before('ownership','navigate',{'symbol':'Entry','limit':40})

    def test_next_page_is_reserved_before_dispatch(self):
        budget=self.budget(25000)
        q=budget.before('ownership','navigate',{})
        budget.after('ownership',q,100,1000)
        with self.assertRaisesRegex(Refusal,'CONVERSATION_VOLUME'):
            budget.before('ownership','navigate',{'offset':1})

    def test_question_limit_and_lifecycle_reserve_are_independent(self):
        budget=self.budget(1000000)
        q=budget.before('ownership','evidence',{})
        for _ in range(39):budget.after('ownership',q,100,10000)
        with self.assertRaisesRegex(Refusal,'QUESTION_VOLUME'):
            budget.before('ownership','evidence',{'offset':39})
        q=budget.before('inventory','evidence',{})
        for _ in range(8):budget.after('inventory',q,100,10000)
        budget.after('inventory',q,100,16700)
        with self.assertRaisesRegex(Refusal,'LIFECYCLE_VOLUME'):
            budget.before('inventory','evidence',{})

    def test_next_response_is_already_reserved_outside_lifecycle(self):
        import math
        from structured_pass import corridor_capacity
        policy={'window_tokens':258400,'startup_tokens':82500,'lifecycle_tokens':48000,
                'margin_tokens':25840,'bytes_per_1000_tokens':2580}
        price=corridor_capacity.price([],policy,initial_tokens=0,overhead_bytes=36751,
                                      overhead_request_bytes=1088)
        self.assertEqual(price['estimated_tokens'],48000+math.ceil((36751+1088+24576)*1000/2035))
        budget=self.budget();budget.lifecycle_bytes=73841
        query=budget.before('inventory','closeout',{})
        budget.after('inventory',query,150,3000)
        budget.evidence_bytes=budget.allowance-24000
        with self.assertRaisesRegex(Refusal,'CONVERSATION_VOLUME'):
            budget.before('inventory','closeout',{})

    def test_unlisted_question_cannot_reset_limits(self):
        with self.assertRaisesRegex(Refusal,'OBLIGATION_UNKNOWN'):
            self.budget().before('ownership-again','evidence',{})

    def test_request_size_is_reserved_before_a_lifecycle_call(self):
        budget=self.budget()
        with self.assertRaisesRegex(Refusal,'LIFECYCLE_VOLUME'):
            budget.before('inventory','preview',{'operations':[{'text':'x'*100000}]})

    def test_response_that_exhausts_lifecycle_is_still_recorded_and_charged(self):
        class TransportFixture:
            sent=[]
            def rpc(self,method,params=None,**kwargs):
                if method=='tools/list':return bridge.tool_listing('implementer'),0,0
                response={'generation':'G-fixture','volume':{'response_bytes':2000}}
                return {'content':[{'type':'text','text':json.dumps(response)}]},140,2000
        budget=self.budget();budget.lifecycle_bytes=96500
        client=Client(TransportFixture(),'implementer',budget)
        with self.assertRaisesRegex(Refusal,'CONVERSATION_VOLUME'):
            client.call('inventory','status',{})
        self.assertEqual(budget.lifecycle_bytes,98640)
        self.assertEqual(len(client.calls),1)
        self.assertEqual(client.calls[0]['response_bytes'],2000)
        self.assertEqual(len(client.contract.responses),2)


class ObligationTests(unittest.TestCase):
    def inputs(self):
        task=('Obtain identities from your own results. eight logical requests 409600 24576.\n\n'
              'Playbook-required cleanup outside the frozen edit envelope: one kind=static row per family.')
        anchors={}
        for _,anchor,phrase,*_ in RULES:anchors.setdefault(anchor,[]).append(phrase)
        anchors['raw-ram-queue'].append('negative results immediately')
        guidance='\n'.join('<a id="'+key+'"></a>\n'+'\n'.join(values) for key,values in anchors.items())
        return task,guidance,delivered_contract().reference

    def test_rules_bind_actual_text_and_all_required_obligations(self):
        task,guidance,reference=self.inputs();record=bind(task,guidance,reference)
        self.assertEqual({r['id'] for r in record['rows']},{'source','ram','documents','ledger','analogue','deferrals','closeout'})
        verify_text(record,task,guidance)
        with self.assertRaisesRegex(Refusal,'TEXT_CHANGED'):
            verify_text(record,task,guidance+'\nNew required work.')
        with self.assertRaisesRegex(Refusal,'TEXT_MISSING'):
            bind(task,guidance.replace('negative results immediately','positive results only'),reference)
        ram=next(row for row in record['rows'] if row['id']=='ram')['field_contracts']['raw_ram_judgments']
        self.assertIn('changes[].key',ram)
        self.assertIn('changes[].preimage',ram)
        self.assertIn('changes[].fields',ram)

    def test_obligation_fields_follow_the_operation_shape_and_expand_ledger_rows(self):
        record=bind(*self.inputs())
        source=next(row for row in record['rows'] if row['id']=='source')['field_contracts']
        self.assertIn('expression.integer',source['declare'])
        self.assertNotIn('text',source['declare'])
        self.assertNotIn('anchor_id',source['localize'])
        ledger=next(row for row in record['rows'] if row['id']=='ledger')['field_contracts']['ledger_append']
        for field in ('old_name','new_name','reason','confidence','pass_id'):
            self.assertIn('rows[].'+field,ledger)


class PacketReadinessTests(unittest.TestCase):
    def test_application_packet_requires_readiness_in_real_preflight(self):
        from structured_retention import packet_preflight
        # An application proposal cannot use retention success as readiness.
        manifest={'files':{},'external_pins':{},'limits':{'application':{'proposed':True}}}
        with tempfile.TemporaryDirectory(dir=ROOT/'tmp' if (ROOT/'tmp').exists() else ROOT) as directory:
            with self.assertRaisesRegex(Refusal,'READINESS_REQUIRED'):
                packet_preflight(directory,manifest)

    def test_report_dependencies_must_be_inside_the_packet_seal(self):
        from structured_readiness_verify import packet_check
        manifest={'files':{},'external_pins':{},'readiness':dict.fromkeys(
            ('report','task','plan','editor_price','reviewer_price'),'unsealed.json')}
        with self.assertRaisesRegex(Refusal,'READINESS_PIN_MISSING'):
            packet_check(ROOT,manifest)


class InventoryProjectionTests(unittest.TestCase):
    def test_projection_preserves_all_edit_arguments_and_rejects_missing_rows(self):
        from structured_pass import artifact_edits as artifacts
        from structured_pass.investigation_workflow import Workflow
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory).resolve();path='projects/sample/'+artifacts.RAW_RAM_PATH
            rows=[dict.fromkeys(artifacts.FIELDS['raw_ram_judgments'],'') for _ in range(3)]
            for i,row in enumerate(rows):
                row.update(addr_hex=f'0x{i:04x}',status='unreviewed',notes='Retain the negative result.')
            stream=io.StringIO();writer=csv.DictWriter(stream,fieldnames=artifacts.FIELDS['raw_ram_judgments'])
            writer.writeheader();writer.writerows(rows);data=stream.getvalue().encode()
            target=root/path;target.parent.mkdir(parents=True);target.write_bytes(data)
            flow=Workflow.__new__(Workflow);flow.config={'inventory':{'ram_addresses':[0,2]}}
            flow.controller=SimpleNamespace(editor=SimpleNamespace(project='projects/sample/',
                model=lambda generation:SimpleNamespace(capture=root/'capture'),state={
                'current':'G-test','generations':{'G-test':{'checkout':str(root),
                    'manifest':{path:artifacts.digest(data)}}}}))
            result=flow.inventory_targets()
            decoded=[dict(zip(result['columns'],row)) for row in result['records']]
            self.assertEqual(result['preimage'],artifacts.digest(data))
            self.assertEqual(decoded,[{'key':rows[i]['addr_hex'],'row_preimage':artifacts.row_hash(rows[i]),
                **{k:rows[i][k] for k in ('status','proposed_symbol','notes')}} for i in (0,2)])
            op={'preimage':result['preimage'],'changes':[{'key':r['key'],'preimage':r['row_preimage'],
                'fields':{'status':'deferred'}} for r in decoded]}
            updated=artifacts.raw_ram_rows(artifacts.raw_ram_judgments(data,op,'1'))
            self.assertEqual([r['status'] for r in updated],['deferred','unreviewed','deferred'])
            flow.config['inventory']['ram_addresses'].append(3)
            with self.assertRaisesRegex(ValueError,'INVESTIGATION_CHANGED'):flow.inventory_targets()


class ReaderUpgradeTests(unittest.TestCase):
    def test_upgrade_requires_recorded_exact_reader_delta(self):
        with tempfile.TemporaryDirectory() as directory:
            source=Path(directory)/'session/editor/state.json';source.parent.mkdir(parents=True)
            previous={'artifact_edits.py':'old','investigation_workflow.py':'same','model.py':'same'}
            current={**previous,'artifact_edits.py':'new'}
            source.write_text(json.dumps({'reader_hashes':previous}))
            record={'source':{'session':str(source.parents[1]),'pins':{str(source):resume.sha(source)}}}
            controller=SimpleNamespace(editor=SimpleNamespace(state={'reader_hashes':current}))
            with patch.object(resume.service,'reader_hashes',return_value=current):
                with self.assertRaisesRegex(ValueError,'UPGRADE_UNSUPPORTED'):
                    resume.check_reader_upgrade(record,controller)
                record['reader_upgrade']={'kind':'inventory-delivery-v1','previous':previous,'current':current,
                    'changed':['artifact_edits.py'],'source_state':str(source)}
                resume.check_reader_upgrade(record,controller)
                record['reader_upgrade']['previous']['model.py']='fabricated'
                with self.assertRaisesRegex(ValueError,'UPGRADE_UNSUPPORTED'):
                    resume.check_reader_upgrade(record,controller)


if __name__=='__main__':unittest.main()
