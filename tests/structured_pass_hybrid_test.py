"""Hybrid inputs are acquired over the real bridge, never fixture-supplied IDs."""
import copy
import csv
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'scripts'))
from structured_pass import bridge, hybrid_facts, artifact_edits, application
from structured_pass import service, edit_contract
import structured_hybrid_transport as transport
import structured_pass_fixture as fixture


def source_fixture(root, **unused):
    root = Path(root); root.mkdir(parents=True)
    source, rom = root/'sample.asm', root/'sample.nes'
    text = (b'.ORG $8000\nCell .EQU 16\nEntry: LDA $10\nSTA Cell\n'
            b'LDA [$20],Y\nBNE Inner\nInner: RTS\nData: .DB $01,$02,$03,$04\n')
    body = bytes.fromhex('a5108510b120d0006001020304')
    source.write_bytes(text+b'Padding:\n.DB "'+b'A'*(16384-len(body))+b'"\n.END\n')
    rom.write_bytes(b'NES\x1a'+bytes([1])+bytes(11)+body+b'A'*(16384-len(body)))
    return source, rom


class Wire:
    def __init__(self, root, role='implementer', endpoint=None):
        self.root, self.role = root, role
        self.endpoint = endpoint
        self.calls = []

    def call(self, operation, **arguments):
        request = {'jsonrpc':'2.0','id':len(self.calls)+1,'method':'tools/call',
                   'params':{'name':'operation','arguments':{'operation':operation,'arguments':arguments}}}
        if self.endpoint is None:
            output = io.StringIO()
            bridge.mcp(self.root, self.role, 'hybrid', io.StringIO(json.dumps(request)+'\n'), output)
            envelope = json.loads(output.getvalue())
        else:
            envelope = json.loads(transport.exchange(self.endpoint,(json.dumps(request)+'\n').encode()))
        result = json.loads(envelope['result']['content'][0]['text'])
        self.calls.append({'request':request,'response':result})
        return result

    def ok(self, operation, **arguments):
        result = self.call(operation, **arguments)
        if result.get('error'):
            raise AssertionError(result)
        return result


class HybridTests(unittest.TestCase):
    def setUp(self):
        if not os.environ.get('STRUCTURED_PASS_XASM'):
            self.skipTest('Set STRUCTURED_PASS_XASM to the retained producer')
        self.temp = tempfile.TemporaryDirectory(dir=ROOT/'tmp' if (ROOT/'tmp').exists() else ROOT)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        stream = io.StringIO(); writer = csv.DictWriter(stream, fieldnames=artifact_edits.FIELDS['raw_ram_judgments'])
        writer.writeheader()
        for address in (16, 32):
            row = dict.fromkeys(writer.fieldnames, '')
            row.update(addr_hex=f'0x{address:04x}',status='unreviewed')
            writer.writerow(row)
        with patch.object(fixture, 'fixture', source_fixture):
            try:
                self.controller = fixture.prepare(self.root, raw_ram=stream.getvalue().encode(), interface='hybrid-v1')
            except Exception:
                log = self.root/'capture/producer.log'
                if log.exists():print(log.read_text(), file=sys.stderr)
                raise
        self.wire = Wire(self.controller.root)
        self.g = self.wire.ok('status')['generation']

    def records(self, symbol):
        rows = []; offset = 0
        while offset is not None:
            page = self.wire.ok('navigate', generation=self.g, view='records', symbol=symbol, offset=offset)
            rows += page['records']; offset = page['next_offset']
        return rows

    def socket_wire(self, role):
        short = tempfile.TemporaryDirectory(prefix='hy-')
        self.addCleanup(short.cleanup)
        client, writer = transport.prepare(self.root/('endpoint-'+role),self.controller.root,role,Path(short.name)/'s')
        server = transport.Server(json.loads(writer.read_text()))
        thread = threading.Thread(target=server.serve_forever,daemon=True);thread.start()
        self.addCleanup(server.server_close)
        self.addCleanup(thread.join,2)
        self.addCleanup(server.shutdown)
        return Wire(self.controller.root,role,json.loads(client.read_text()))

    def fact(self, family, subject):
        return self.wire.ok('fact', generation=self.g, query={'family':family,'subject':subject})

    def closeout(self, rework=0):
        info = self.wire.ok('documents', generation=self.g)
        return [{'kind':'scorecard_update','pass_id':info['pass_id'],
                 'preimage':info['scorecard']['preimage'], 'fields':{'focus':'Synthetic hybrid cycle','notes':'Offline semantics.'}},
                {'kind':'closeout','pass_id':info['pass_id'],'deferrals_preimage':info['deferrals']['preimage'],
                 'deferrals':[],'rework_items':rework,'learning':'_None._'}]

    def rename(self):
        record = self.records('Cell')[0]
        ident = record['record_id']
        access = self.fact('ram', 16)
        refs = self.fact('references', ident)
        inspection = self.wire.ok('inspect', generation=self.g, symbol='Cell')
        return [{'kind':'rename','declaration_id':ident,'old_name':'Cell','new_name':'Capacity',
                 'preimage':record['preimage_sha256'],'citations':[refs['fact_id'], access['fact_id']]},
                {'kind':'ledger_append', 'path':inspection['ledger']['path'],
                 'preimage':inspection['ledger']['sha256'], 'rows':[{'old_name':'Cell','new_name':'Capacity',
                 'reason':'Synthetic bounded counter','confidence':'high','pass_id':'1'}]}, *self.closeout()]

    def unchanged_refusal(self, operations, expected):
        before = self.controller.editor.state_path.read_bytes()
        result = self.wire.call('preview', generation=self.g, operations=operations)
        self.assertEqual(result.get('error'), expected, result)
        self.assertEqual(result['error_class'], 'correctable')
        self.assertEqual(self.controller.editor.state_path.read_bytes(), before)
        return result

    def test_rename_refuses_wrong_subject_then_accepts_and_binds_confirmation(self):
        operations = self.rename()
        wrong = self.fact('ram', 32)['fact_id']
        broken = copy.deepcopy(operations); broken[0]['citations'][1] = wrong
        self.unchanged_refusal(broken, 'FACT_SUBJECT_MISMATCH')
        result = self.wire.ok('preview', generation=self.g, operations=operations)
        self.assertEqual(result['fact_bindings'], 2)
        confirmed = self.wire.ok('confirm', generation=self.g, preview_digest=result['preview_digest'])
        self.assertEqual(confirmed['status'], 'draft')
        self.assertNotIn('investigation', self.wire.ok('status'))

    def test_missing_and_invented_facts_refuse(self):
        operations = self.rename()
        broken = copy.deepcopy(operations); broken[0].pop('citations')
        self.unchanged_refusal(broken, 'FACT_SUBJECT_MISMATCH')
        broken[0]['citations'] = ['0'*64]
        self.unchanged_refusal(broken, 'FACT_MISSING')

    def test_each_citation_requires_its_own_subject(self):
        operations = self.whole_batch()
        unrelated = self.fact('ram', 300)['fact_id']
        checked = 0
        for index, operation in enumerate(operations):
            for position in range(len(operation.get('citations', []))):
                with self.subTest(kind=operation['kind'], index=index, citation=position):
                    broken = copy.deepcopy(operations)
                    broken[index]['citations'][position] = unrelated
                    expected = 'FACT_MISSING' if operation.get('claims') else 'FACT_SUBJECT_MISMATCH'
                    self.unchanged_refusal(broken, expected)
                    checked += 1
        self.assertEqual(checked, 15)
        self.assertIn('preview_digest', self.wire.ok('preview', generation=self.g, operations=operations))

    def test_prose_requires_a_citation_without_an_explicit_claim(self):
        operations = self.whole_batch()
        prose = next(op for op in operations if op['kind'] == 'document_patch')
        prose.pop('claims')
        cited = copy.deepcopy(operations)
        prose['citations'] = []
        self.unchanged_refusal(operations, 'FACT_MISSING')
        self.assertIn('preview_digest', self.wire.ok('preview', generation=self.g, operations=cited))

    def test_data_inventory_requires_a_current_label(self):
        operations = self.whole_batch()
        for index, operation in enumerate(operations):
            if operation['kind'] not in ('extent_rows', 'blob_rows'):
                continue
            with self.subTest(kind=operation['kind']):
                broken = copy.deepcopy(operations)
                change = broken[index]['changes'][0]
                change['key'] = change['row']['label'] = 'NoCurrentDataLabel'
                self.unchanged_refusal(broken, 'FACT_SUBJECT_MISMATCH')
        self.assertIn('preview_digest', self.wire.ok('preview', generation=self.g, operations=operations))

    def test_delete_requires_the_selected_declarations_reference_set(self):
        symbol = self.wire.ok('navigate', generation=self.g, view='symbols', contains='Padding')['records'][0]
        record = self.fact('record', symbol['record_id'])['records'][0]
        references = self.fact('references', symbol['record_id'])
        self.assertEqual(references['count'], 0)
        operation = {'kind':'delete_declaration', 'declaration_id':symbol['record_id'],
                     'preimage':record['preimage_sha256'], 'reason':'Remove an unused fixture boundary',
                     'citations':[references['fact_id']]}
        operations = [operation, *self.closeout()]
        unrelated = self.fact('ram', 300)['fact_id']
        broken = copy.deepcopy(operations); broken[0]['citations'] = [unrelated]
        self.unchanged_refusal(broken, 'FACT_SUBJECT_MISMATCH')
        self.assertIn('preview_digest', self.wire.ok('preview', generation=self.g, operations=operations))

    def test_shared_refusal_diagnostic_survives_the_socket_bridge(self):
        self.wire = self.socket_wire('implementer')
        operations = self.rename()
        broken = [operations[0], *operations]
        result = self.unchanged_refusal(broken, 'DUPLICATE_RENAME')
        self.assertEqual(result['reference'], {'operation':'contract'})
        self.assertEqual(result['details']['field'], 'arguments')
        self.assertIn('operations', result['details']['expected']['required'])
        self.assertIn('preview_digest', self.wire.ok('preview',generation=self.g,operations=operations))

    def test_scoped_document_patch(self):
        path = fixture.PROJECT+'docs/reverse_engineering/WORKING_NOTES.md'
        part = self.wire.ok('document_slice', generation=self.g, path=path, start=0, end=1)
        fact = self.fact('ram', 16)
        op = {'kind':'document_patch','path':path,'preimage':part['preimage'], 'start':0,'end':1,
              'range_preimage':part['range_preimage'], 'text':'# Current notes\n',
              'reason':'Maintain the scoped heading','citations':[fact['fact_id']]}
        result = self.wire.ok('preview', generation=self.g, operations=[op,*self.closeout()])
        self.assertIn('preview_digest', result)
        self.assertNotIn('Synthetic project.', part['text'])

    def test_reviewer_cannot_mutate_and_contract_has_no_admission(self):
        review = Wire(self.controller.root, 'reviewer')
        result = review.call('preview', generation=self.g, operations=self.rename())
        self.assertEqual(result['error'], 'UNKNOWN_OPERATION')
        spec = review.ok('contract')
        self.assertIn('fact', spec['role_operations']['reviewer'])
        self.assertNotIn('investigation-assignment', json.dumps(spec))
        fields = review.ok('contract', section='fields')
        self.assertIn('source_expression', fields['types'])
        self.assertIn('document_slice.preimage', fields['types']['document_fields']['preimage']['source'])
        self.assertIn('fact.fact_id', fields['types']['hybrid_submission_fields']['citations']['source'])
        reads = review.ok('contract', section='reads')
        self.assertIn('ram_compact',reads['evidence_views'])
        self.assertIn('instructions',reads['search']['queries'])
        guidance = review.ok('guidance',name='AGENTS.md')
        self.assertIn('admission pricing are retired',guidance['applicability'])

    def test_partial_citation_object_and_new_argument_shapes_refuse_unchanged(self):
        operations = self.rename()
        operations[0]['citations'] = [{'fact_id':operations[0]['citations'][0],'records':[]}]
        self.unchanged_refusal(operations,'FACT_MISSING')
        from structured_pass.hybrid_interface import EXTRA
        before = self.controller.editor.state_path.read_bytes()
        for name, (required, optional) in EXTRA.items():
            arguments = {key:None for key in required}
            arguments['unknown_nested_key'] = 'not retained'
            response = self.wire.call(name,**arguments)
            self.assertEqual(response['error_class'],'correctable',(name,response))
            self.assertEqual(response['error'],'REQUEST_SCHEMA',(name,response))
        self.assertEqual(self.controller.editor.state_path.read_bytes(),before)

    def test_computed_constant_cannot_evade_its_native_ram_subject(self):
        record = self.records('Entry')[0]
        anchor = self.fact('record',record['record_id'])
        ram = self.fact('ram',16)
        operation = {'kind':'declare','anchor_id':record['record_id'],
            'preimage':record['preimage_sha256'],'name':'ComputedAlias','declaration_kind':'equ',
            'expression':{'operator':'+','operands':[{'integer':8},{'integer':8}]},
            'reason':'Native evaluated constant subject control','citations':[anchor['fact_id']]}
        preview = self.wire.ok('preview',generation=self.g,operations=[operation,*self.closeout()])
        candidate = self.wire.ok('confirm',generation=self.g,preview_digest=preview['preview_digest'])['candidate']
        result = self.wire.call('validate',cid=candidate)
        self.assertEqual(result['error'],'FACT_SUBJECT_MISMATCH')
        self.assertEqual(self.wire.ok('status')['generation'],self.g)
        operation['citations'].append(ram['fact_id'])
        preview = self.wire.ok('preview',generation=self.g,operations=[operation,*self.closeout()])
        candidate = self.wire.ok('confirm',generation=self.g,preview_digest=preview['preview_digest'])['candidate']
        self.assertEqual(self.wire.ok('validate',cid=candidate)['status'],'validated')

    def whole_batch(self):
        operations = self.rename()[:-2]
        entry = self.records('Entry')
        owner = entry[0]
        inner_records = self.records('Inner')
        inner = inner_records[0]
        data = self.records('Data')
        data_fact = self.fact('data', data[0]['record_id'])
        owner_fact = self.fact('record', owner['record_id'])
        ram = self.fact('ram', 16)
        self.assertGreater(ram['unresolved_count'], 0)
        raw = next(row for row in entry if row.get('mnemonic') == 'LDA' and row['operand_value'] == 16)
        expr = raw['expressions'][0]
        expression_fact = self.fact('expression', expr['record_id'])
        operations += [
            {'kind':'declare','reason':'Synthetic address alias','anchor_id':owner['record_id'],
             'preimage':owner['preimage_sha256'],'name':'CounterAlias','declaration_kind':'equ',
             'expression':{'integer':16},'citations':[owner_fact['fact_id'],ram['fact_id']]},
            {'kind':'replace_expression','reason':'Bind the counter operand',
             'expression_id':expr['record_id'],'preimage':expression_fact['records'][0]['preimage'],
             'expression':{'declaration_id':'new:CounterAlias'},
             'citations':[expression_fact['fact_id'],ram['fact_id']]},
            {'kind':'localize','reason':'Branch-only return inside the entry routine',
             'declaration_id':inner['record_id'],'preimage':inner['preimage_sha256'],
             'scope_id':owner['record_id'],'new_name':'@@return',
             'citations':[self.fact('references',inner['record_id'])['fact_id'],owner_fact['fact_id']]},
        ]
        returning = next(row for row in inner_records if row.get('mnemonic') == 'RTS')
        operations.append({'kind':'comment_insert','reason':'Exercise preservation of a fixture invariant',
            'anchor_id':returning['record_id'],'preimage':returning['preimage_sha256'],
            'text':'; Synthetic invariant: entry and branch share the return address.', 'position':'inline',
            'citations':[self.fact('record',returning['record_id'])['fact_id']]})
        operations[1]['rows'].append({'old_name':'Inner','new_name':'@@return',
            'reason':'Synthetic branch-only target','confidence':'high','pass_id':'1'})
        record = next(row for row in data if row['kind'] == 'DATA_NODE')
        values = [row['record_id'] for row in data_fact['records'] if row['statement_id'] == record['record_id']]
        self.assertEqual(len(values), 4)
        operations.append({'kind':'reflow_data','reason':'Two pairs in the synthetic format',
            'record_ids':[record['record_id']], 'preimages':[record['preimage_sha256']],
            'groups':[values[:2],values[2:]], 'citations':[data_fact['fact_id']]})
        ram_rows = self.wire.ok('evidence', generation=self.g, view='artifact_rows', artifact='raw_ram_judgments')
        # Each row comes from the offered inventory view, including negative results.
        keys = list(dict.fromkeys(row['key'] for row in ram_rows['records']))
        changes = [{'key':key, 'preimage':next(row['row_preimage'] for row in ram_rows['records'] if row['key']==key),
                    'fields':{'status':'deferred','notes':'Indirect consumers remain unresolved.'}} for key in keys]
        operations.append({'kind':'raw_ram_judgments', 'preimage':ram_rows['preimage'],
            'reason':'Record both unresolved subjects','changes':changes,
            'citations':[self.fact('ram', int(key,16))['fact_id'] for key in keys]})
        for kind in ('extent_rows','blob_rows'):
            inventory = self.wire.ok('evidence',generation=self.g,view='artifact_rows',artifact=kind)
            row = ({'label':'Data','expected_size':'4','reason':'Four native emitted bytes'} if kind=='extent_rows' else
                   {'label':'Dat*','disposition':'record_table','format':'Two byte pairs',
                    'artifact':'WORKING_NOTES.md','consumer_evidence':'Synthetic fixture',
                    'pointer_evidence':'Native operands have no pointer bindings',
                    'extent_evidence':'Four native emitted bytes','reflow_status':'reflowed','notes':'Mechanics only'})
            operations.append({'kind':kind,'preimage':inventory['preimage'],'reason':'Record the native data subject',
                'changes':[{'key':row['label'],'preimage':None,'row':row}],'citations':[data_fact['fact_id']]})
        path = fixture.PROJECT+'docs/reverse_engineering/WORKING_NOTES.md'
        part = self.wire.ok('document_slice', generation=self.g, path=path, start=0, end=1)
        operations.append({'kind':'document_patch','path':path,'preimage':part['preimage'],
            'start':0,'end':1,'range_preimage':part['range_preimage'],
            'text':'# Notes\n\nData contains two byte pairs.\n', 'reason':'Describe the synthetic paired format',
            'citations':[data_fact['fact_id']],
            'claims':[{'kind':'data_format','subject':data[0]['record_id'],'fact_id':data_fact['fact_id']}]})
        closing = self.closeout()
        closing[-1]['deferrals'] = [{'kind':'static','subject':'Indirect access ownership',
                                     'revisit_condition':'Resolve indirect targets before a stable global name.'}]
        return [*operations,*closing]

    def publish(self, operations):
        preview = self.wire.ok('preview', generation=self.g, operations=operations)
        offset = preview['next_offset']
        while offset is not None:
            page = self.wire.ok('preview_page',generation=self.g,preview_digest=preview['preview_digest'],offset=offset)
            offset = page['next_offset']
        candidate = self.wire.ok('confirm',generation=self.g,preview_digest=preview['preview_digest'])['candidate']
        validation = self.wire.ok('validate', cid=candidate)
        self.assertEqual(validation['status'],'validated',validation)
        result = self.wire.ok('publish',cid=candidate)
        self.g = result['generation']
        return result

    def review_all(self, review):
        status = review.ok('status')
        pages = []
        for base, head in status['handoff']['coverage']['required_edges']:
            offset = 0
            while offset is not None:
                page = review.ok('review',ticket=status['ticket'],generation=head,base_generation=base,offset=offset,limit=40)
                pages.append(page); offset = page['next_offset']
        return status, pages

    def test_complete_cycle_every_write_has_inputs_and_citations_survive_rework(self):
        self.wire = self.socket_wire('implementer')
        operations = self.whole_batch()
        spec = self.wire.ok('contract')
        for operation in operations:
            edit_contract.check(operation,spec['operations'][operation['kind']],'REQUEST_SCHEMA')
        for index, op in enumerate(operations):
            if not op.get('citations'):
                continue
            bad = copy.deepcopy(operations)
            bad[index]['citations'] = ['0'*64]
            if bad[index].get('claims'):
                bad[index]['claims'][0]['fact_id'] = '0'*64
            self.unchanged_refusal(bad,'FACT_MISSING')
        first = self.publish(operations)
        read_path = Path(first['read_path'])
        first_target = read_path.resolve()
        review = self.socket_wire('reviewer')
        status, pages = self.review_all(review)
        facts = [change for page in pages for change in page['changes'] if change['kind']=='structured_fact_review']
        self.assertTrue(any(row.get('fact',{}).get('unresolved_count',0)>0 for row in facts))
        retained = next(row['fact'] for row in facts if row.get('fact',{}).get('unresolved_count',0)>0)
        detail = review.ok('fact_detail',fact_id=retained['fact_id'])
        self.assertEqual(detail['generation'],retained['generation'])
        self.assertEqual(detail['set_sha256'],retained['set_sha256'])
        review.ok('request-changes',ticket=status['ticket'],report='Verdict: CHANGES_REQUESTED\nClarify the document heading.\n\n## Learning Candidates\n\n_None._\n')
        # Discard the scripted editor history. Fresh reads recover all identities.
        self.wire = Wire(self.controller.root,endpoint=self.wire.endpoint)
        self.g = self.wire.ok('status')['generation']
        path = fixture.PROJECT+'docs/reverse_engineering/WORKING_NOTES.md'
        part = self.wire.ok('document_slice', generation=self.g,path=path,start=0,end=1)
        record = self.records('Data')[0]
        fresh = self.fact('data', record['record_id'])
        rework = [{'kind':'document_patch','path':path,'preimage':part['preimage'],
                   'start':0,'end':1,'range_preimage':part['range_preimage'],'text':'# Paired data\n',
                   'reason':'Clarify the heading','citations':[fresh['fact_id']]},*self.closeout(1)]
        stale = copy.deepcopy(rework); stale[0]['citations'] = operations[-3]['citations']
        self.unchanged_refusal(stale,'FACT_STALE')
        second = self.publish(rework)
        self.assertEqual(second['read_path'], str(read_path))
        self.assertNotEqual(read_path.resolve(), first_target)
        self.assertEqual((read_path/path).read_text().splitlines()[0], '# Paired data')
        self.wire.ok('reready',response='Clarified the heading.\n\n## Learning Candidates\n\n_None._\n')
        status, pages = self.review_all(review)
        review.ok('approve',ticket=status['ticket'],report='Verdict: APPROVED\nSynthetic lifecycle only.\n\n## Learning Candidates\n\n_None._\n')
        closed = self.wire.ok('closeout')
        # This is the disposable fixture repository, never the owner checkout.
        fixture.git(self.root/'repo','checkout','-qb','projects')
        fixture.git(self.root/'repo','config','user.name','Fixture')
        fixture.git(self.root/'repo','config','user.email','fixture@example.invalid')
        result = application.apply(self.controller.root,self.root/'repo',commit=True)
        self.assertEqual(result['status'],'committed')
        self.assertNotEqual(first['generation'],second['generation'])
        self.assertEqual(closed['closed_generation'],second['generation'])

    def test_socket_writer_binds_role_and_refuses_wrong_capability(self):
        # A short disposable socket path avoids Unix sun_path truncation.
        with tempfile.TemporaryDirectory(prefix='hy-') as short:
            config_dir = self.root/'endpoint'
            client, writer = transport.prepare(config_dir,self.controller.root,'reviewer',Path(short)/'s')
            server = transport.Server(json.loads(writer.read_text()))
            thread = threading.Thread(target=server.serve_forever,daemon=True);thread.start()
            self.addCleanup(server.server_close)
            self.addCleanup(thread.join,2)
            self.addCleanup(server.shutdown)
            config = json.loads(client.read_text())
            payload = json.dumps({'jsonrpc':'2.0','id':1,'method':'tools/call','params':{'name':'operation',
                'arguments':{'operation':'preview','arguments':{'generation':self.g,'operations':[]}}}}).encode()+b'\n'
            result = json.loads(transport.exchange(config,payload))
            self.assertEqual(json.loads(result['result']['content'][0]['text'])['error'],'UNKNOWN_OPERATION')
            invalid = {**config,'capability':'wrong'}
            result = json.loads(transport.exchange(invalid,payload))
            self.assertEqual(result['error']['message'],'TRANSPORT_REFUSED')

    def test_fixed_job_and_scoped_inventory_do_not_modify_the_generation(self):
        before = self.controller.editor.state_path.read_bytes()
        rows = self.wire.ok('ram_rows',generation=self.g,addresses=[16,32])
        self.assertEqual([r['key'] for r in rows['records']],['0x0010','0x0020'])
        denied = self.wire.call('job',generation=self.g,name='project-inventory; touch escape')
        self.assertEqual(denied['error_class'],'correctable')
        result = self.wire.ok('job',generation=self.g,name='project-inventory')
        self.assertEqual(result['result']['exit_code'],0)
        log = self.wire.ok('job_result',job_id=result['job_id'])
        self.assertIn('simulated-quality-gate','\n'.join(log['lines']))
        self.assertEqual(self.controller.editor.state_path.read_bytes(),before)
        self.assertFalse((self.controller.root/'editor/jobs'/result['job_id']/'checkout').exists())

    def test_document_payload_does_not_grow_with_unrelated_text(self):
        path = fixture.PROJECT+'docs/reverse_engineering/WORKING_NOTES.md'
        results = []
        for multiplier in (1, 10):
            folder = self.root/str(multiplier)
            original = '# Notes\n\n'+('Unrelated historical section.\n'*1000*multiplier)
            with patch.object(fixture,'fixture',source_fixture):
                controller = fixture.prepare(folder, notes=original, interface='hybrid-v1')
            wire = Wire(controller.root)
            generation = wire.ok('status')['generation']
            result = wire.ok('document_slice',generation=generation,path=path,start=0,end=1)
            fact = wire.ok('fact',generation=generation,query={'family':'ram','subject':16})
            operation = {'kind':'document_patch','path':path,'preimage':result['preimage'],
                         'start':0,'end':1,'range_preimage':result['range_preimage'],
                         'text':'# Revised notes\n','reason':'Scoped heading control','citations':[fact['fact_id']]}
            closing = fixture.closeout_ops(controller,generation)
            preview = wire.ok('preview',generation=generation,operations=[operation,*closing])
            cid = wire.ok('confirm',generation=generation,preview_digest=preview['preview_digest'])['candidate']
            validated = wire.ok('validate',cid=cid)
            self.assertEqual(validated['status'],'validated',validated)
            # Postcondition only: not a source of edit arguments.
            controller.editor.reload()
            after = (Path(controller.editor.state['candidates'][cid]['checkout'])/path).read_text()
            self.assertEqual(after,'# Revised notes\n'+original[len('# Notes\n'):])
            results.append((len(json.dumps(result)),len(json.dumps(operation))))
        self.assertLessEqual(abs(results[1][0]-results[0][0]),2) # total_lines gains one digit
        self.assertEqual(results[0][1],results[1][1])

    def test_changed_fact_store_and_unbound_native_preview_cannot_confirm(self):
        operations = self.rename()
        preview = self.wire.ok('preview',generation=self.g,operations=operations)
        self.controller.editor.reload()
        native = self.controller.editor.state['hybrid_previews'][preview['preview_digest']]['native_preview']
        before = self.controller.editor.state_path.read_bytes()
        result = self.wire.call('confirm',generation=self.g,preview_digest=native)
        self.assertEqual(result['error'],'PREVIEW_REQUIRED')
        self.assertEqual(self.controller.editor.state_path.read_bytes(),before)
        path = self.controller.editor.root/'facts'/(operations[0]['citations'][0]+'.json')
        body = json.loads(path.read_bytes()); body['count'] += 1
        path.write_text(json.dumps(body))
        result = self.wire.call('confirm',generation=self.g,preview_digest=preview['preview_digest'])
        self.assertEqual(result['error'],'FACT_STORE_CHANGED')
        self.assertEqual(self.controller.editor.state_path.read_bytes(),before)

    def test_unknown_nested_keys_and_wrong_claim_subject_refuse_unchanged(self):
        operations = self.whole_batch()
        for target in ('operation','query','claim'):
            bad = copy.deepcopy(operations)
            if target == 'operation':
                bad[0]['invented'] = 'not an edit field'
                self.unchanged_refusal(bad,'REQUEST_SCHEMA')
            elif target == 'claim':
                bad[-3]['claims'][0]['invented'] = 'not a claim field'
                self.unchanged_refusal(bad,'REQUEST_SCHEMA')
            else:
                before = self.controller.editor.state_path.read_bytes()
                result = self.wire.call('fact',generation=self.g,query={'family':'ram','subject':16,'invented':1})
                self.assertEqual(result['error'],'REQUEST_SCHEMA')
                self.assertEqual(self.controller.editor.state_path.read_bytes(),before)
        bad = copy.deepcopy(operations)
        bad[-3]['claims'][0]['subject'] = self.records('Entry')[0]['record_id']
        self.unchanged_refusal(bad,'FACT_SUBJECT_MISMATCH')

    def test_data_inventory_claims_need_their_own_native_subject(self):
        operations = self.whole_batch()
        symbol = self.wire.ok('navigate',generation=self.g,view='symbols',contains='Padding')['records'][0]
        wrong = self.fact('data', symbol['record_id'])['fact_id']
        for index, op in enumerate(operations):
            if op['kind'] in ('extent_rows','blob_rows'):
                bad = copy.deepcopy(operations);bad[index]['citations'] = [wrong]
                self.unchanged_refusal(bad,'FACT_SUBJECT_MISMATCH')

    def test_inventory_citation_checks_preserve_nested_shape_refusals(self):
        operations = self.whole_batch()
        for index, op in enumerate(operations):
            if op['kind'] not in ('extent_rows','blob_rows','raw_ram_judgments'):continue
            for broken in (None, {}, {**op['changes'][0], 'invented':True}):
                bad = copy.deepcopy(operations);bad[index]['changes'] = [broken]
                result = self.wire.call('preview',generation=self.g,operations=bad)
                self.assertEqual(result['error_class'],'correctable',result)
                self.assertIn(result['error'],('REQUEST_SCHEMA','ARTIFACT_EDIT_SCHEMA'))


if __name__ == '__main__':
    unittest.main()
