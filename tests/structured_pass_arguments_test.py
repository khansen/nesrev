"""First-contact mistakes against real offered routes, before any client run."""
import copy
import json
import os
from pathlib import Path
import unittest

import structured_pass_pagination_test as pagination
from structured_pass_fixture import closeout_ops, rename_ops
from structured_pass import operation_contract as contract
from structured_pass import edit_contract, artifact_edits, search
from structured_pass.model import digest

# Unknown lookup keys are distinct from valid free-text queries returning no hits.
UNKNOWN = {
    'generation':'G-unknown', 'base_generation':'E-unknown', 'ticket':'E-unknown',
    'cid':'C-unknown', 'preview_digest':'unknown-preview', 'input_id':'not-declared',
    'symbol':'NoSuchSymbol', 'record_id':'unknown-record', 'set_id':'unknown-set',
    'view':'unknown-view', 'kind':'unknown-kind', 'span':'unknown-span',
    'decoder':'unknown-decoder', 'artifact':'unknown-artifact',
    'path':'projects/sample/docs/reverse_engineering/NOPE.md',
    'continuation':'unknown-continuation', 'analogue_index':999, 'revision':999,
    'attempt':999, 'sequence':999, 'address':99999, 'byte_offset':10**9, 'byte_count':99999,
    'offset':10**9, 'limit':20000, 'query':{'kind':'unknown-kind'},
    'operations':[{'kind':'unknown-kind'}],
    'claims':[{'id':'unknown-claim'}],
    'decisions':[{'statement':'Synthetic decision','claims':['unknown-claim']}],
}
# These are authored text or filters, not foreign keys. A spelling with no match
# is legal; type and missing-required tests still apply.
FREE = {'names','contains','key','report','response'}
MUTATIONS = {'preview','confirm','validate','publish','start_chain','reready','closeout',
             'approve','request-changes','checkpoint'}


def nested_objects(value, path=()):
    """Walk every submitted object, including objects inside arrays."""
    if isinstance(value,dict):
        if path:yield path
        for key,item in value.items():yield from nested_objects(item,path+(key,))
    elif isinstance(value,list):
        for index,item in enumerate(value):yield from nested_objects(item,path+(index,))


class ArgumentTests(unittest.TestCase):
    setUpClass = classmethod(pagination.PaginationTests.setUpClass.__func__)
    call = classmethod(pagination.PaginationTests.call.__func__)
    cases = pagination.PaginationTests.cases

    def all_cases(self, profile):
        cases = [(op,args) for op,args,_ in self.cases(profile)]
        g = self.ig if profile=='investigator' else self.g
        cases += [('status',{}), ('inspect',{'generation':g,'symbol':'Entry'}),
                  ('documents',{'generation':g})]
        model=(self.ic if profile=='investigator' else self.c).editor.model(g)
        data_id=model.ids[model.document['data'][0]['syntax_id']]
        cases += [('evidence',{'generation':g,'view':'decode','record_id':data_id,
                              'decoder':'bytes','byte_offset':0,'byte_count':1}),
                  ('evidence',{'generation':g,'view':'artifact_rows','artifact':'extent_rows','key':'absent'})]
        if profile!='investigator':cases.append(('candidate_status',{'cid':self.cid}))
        if profile=='investigator':
            cases.append(('checkpoint',{'generation':g,'claims':[], 'decisions':[]}))
        elif profile=='editor':
            cases += [('preview',{'generation':g,'operations':closeout_ops(self.c,g,notes='Synthetic proposal.')}),
                ('confirm',{'generation':g,'preview_digest':self.preview}),
                ('validate',{'cid':self.cid}),('publish',{'cid':self.cid}),
                ('start_chain',{'generation':g}),('reready',{'response':'Synthetic reply.'}),('closeout',{})]
        else:
            cases += [(op,{'ticket':self.ticket,'report':'Synthetic report.'}) for op in ('approve','request-changes')]
        return cases

    def test_all_arguments_recover_before_mutation(self):
        rows=[]
        for profile in ('investigator','editor','reviewer'):
            role='reviewer' if profile=='reviewer' else 'implementer'
            mode='investigation' if profile=='investigator' else 'corridor'
            cases=self.all_cases(profile)
            self.assertEqual({op for op,_ in cases},set(contract.offered(role,mode)))
            covered=set()
            for op,args in cases:
                spec=contract.entry(op,role,mode)
                for field in spec['required']+spec['optional']:
                    covered.add((op,field))
                    wrong=[] if field=='query' else {'private-invalid-value':1}
                    mistakes=[('wrong-type',{**args,field:wrong})]
                    if field in spec['required']:
                        mistakes.append(('missing',{k:v for k,v in args.items() if k!=field}))
                    if field in UNKNOWN:mistakes.append(('unknown',{**args,field:copy.deepcopy(UNKNOWN[field])}))
                    else:self.assertIn(field,FREE,(op,field))
                    for mistake,bad in mistakes:
                        editor=self.ic.editor if profile=='investigator' else self.c.editor
                        before=editor.state_path.read_bytes()
                        try:
                            result=self.call(profile,op,bad)
                        except Exception as error:
                            result={'error':'UNCAUGHT_'+type(error).__name__,'error_class':'terminal'}
                        detail=result.get('details',{}); named=detail.get('field','')
                        names=named.replace('/','.').replace('[]','').split('.')
                        good=(result.get('error_class')=='correctable' and field in names)
                        rows.append({'profile':profile,'operation':op,'field':field,'mistake':mistake,
                            'error':result.get('error'),'class':result.get('error_class'),
                            'diagnostic':detail,'passed':good})
                        with self.subTest(profile=profile,operation=op,field=field,mistake=mistake):
                            self.assertTrue(good,result)
                            self.assertNotEqual(result.get('error'),'INTERNAL_SERVICE_ERROR')
                            self.assertNotIn('private-invalid-value',json.dumps(result))
                            if op in MUTATIONS:self.assertEqual(editor.state_path.read_bytes(),before)
            expected={(op,f) for op in contract.offered(role,mode)
                      for f in contract.entry(op,role,mode)['required']+contract.entry(op,role,mode)['optional']}
            self.assertEqual(covered,expected)
        if os.environ.get('ARGUMENT_SWEEP_REPORT'):
            Path(os.environ['ARGUMENT_SWEEP_REPORT']).write_text(json.dumps(rows,indent=2)+'\n')

    def test_unsupported_legacy_mutations_are_not_offered(self):
        for profile in ('investigator','editor','reviewer'):
            for op in ('propose','amend'):
                result=self.call(profile,op,{'generation':self.ig if profile=='investigator' else self.g})
                expected=('INVESTIGATION_READ_ONLY','terminal') if profile=='investigator' else ('UNKNOWN_OPERATION','correctable')
                self.assertEqual((result['error'],result['error_class']),expected)

    def test_unknown_nested_keys_recover_before_mutation(self):
        rows=[]
        def sweep(profile,op,args):
            for path in nested_objects(args):
                bad=copy.deepcopy(args);obj=bad
                for key in path:obj=obj[key]
                obj['private-invalid-value']='decimal' if path[-1]=='formats' else 'unexpected'
                editor=self.ic.editor if profile=='investigator' else self.c.editor
                before=editor.state_path.read_bytes()
                flow_before=json.loads((self.flow.root/'state.json').read_bytes())
                result=self.call(profile,op,bad)
                field=result.get('details',{}).get('field','')
                expected=next(key for key in reversed(path) if isinstance(key,str))
                # Recursive expressions use the same expression contract at
                # each depth, rather than a depth-dependent field vocabulary.
                if expected=='operands':expected='expression'
                passed=result.get('error_class')=='correctable' and expected in field
                rows.append({'profile':profile,'operation':op,'path':list(path),
                    'mistake':'unknown-nested-key','error':result.get('error'),
                    'class':result.get('error_class'),'diagnostic':result.get('details'),
                    'passed':passed})
                with self.subTest(profile=profile,operation=op,path=path):
                    self.assertTrue(passed,result)
                    self.assertNotIn('private-invalid-value',json.dumps(result))
                    self.assertEqual(editor.state_path.read_bytes(),before)
                    after=json.loads((self.flow.root/'state.json').read_bytes())
                    for entry in after['sessions']:
                        after['sessions'][entry]['journal']=flow_before['sessions'][entry]['journal']
                    self.assertEqual(after,flow_before)

        # The ordinary matrix seeds cover every offered operation. Recursively
        # mutate their objects too, then add variants with populated child objects.
        for profile in ('investigator','editor','reviewer'):
            for op,args in self.all_cases(profile):sweep(profile,op,args)
            g=self.ig if profile=='investigator' else self.g
            catalog=self.call(profile,'search',{'generation':g,'query':{'kind':'catalogue'}})
            queries=[{'kind':'catalogue'},
                {'kind':'instructions','alternatives':[[{'mnemonics':['LDA']}]],
                 'context':{'before':0,'after':0}},
                {'kind':'text','inputs':[catalog['rows'][0]['input_id']],'terms':['Synthetic'],
                 'context':{'before':0,'after':0}}]
            self.assertEqual({q['kind'] for q in queries},set(search.QUERY_SCHEMAS))
            for query in queries:
                args={'generation':g,'query':query}
                self.assertNotIn('error_class',self.call(profile,'search',args))
                sweep(profile,'search',args)

        claim={'id':'finding','kind':'unknown','subject':'Synthetic corridor','statement':'Unresolved',
               'confidence':'unknown','citations':[],'searched_sets':[],'unknowns':'Needs review','contrary':[]}
        citation=self.call('investigator','citation',{'generation':self.ig,'kind':'record',
                                                   'record_id':self.record_id})['records'][0]
        native={key:citation[key] for key in ('id','sha256')}
        page=self.call('investigator','input',{'generation':self.ig,'input_id':'guidance-startup'})
        span={'input_id':'guidance-startup','sha256':page['sha256'],'start':0,'end':1}
        for cited in (native,span):
            args={'generation':self.ig,'claims':[{**claim,'citations':[dict(cited)],'contrary':[dict(cited)],
                'dependencies':[{'partition_id':'first','claim_id':'support'}],
                'conflicts':[{'partition_id':'first','claim_id':'support'}]}, {**claim,'id':'support'}],
                'decisions':[{'statement':'Defer','claims':['finding']}]}
            self.assertNotIn('error_class',self.call('investigator','checkpoint',args))
            sweep('investigator','checkpoint',args)

        # Every accepted edit kind has an outer shape check, even when its
        # semantic prerequisites need a different fixture. Populate those keys
        # so the injected extra key, not a missing field, causes the refusal.
        for owner in edit_contract.owners():
            for kind,spec in owner.OPERATION_SCHEMAS.items():
                op={key:None for key in spec['required']};op['kind']=kind
                sweep('editor','preview',{'generation':self.g,'operations':[op]})

        # Valid editable examples exercise the child schemas through dispatch.
        from structured_pass_fixture import prepare
        from structured_pass_ram_test import ledger, operation
        data=ledger();original=type(self).c
        type(self).c=prepare(self.root/'nested-editor',raw_ram=data)
        try:
            c=self.c;g=c.editor.state['current'];m=c.editor.model(g)
            pre=lambda n:digest(m.source[slice(*m.ranges[n])])
            cell=m.declarations['Cell'];word=m.document['data'][0]
            exprs={e['id']:n for n,e in m.expression_records.items()}
            operand=exprs[word['operands'][0]['expression_id']]
            expression={'operator':'+','operands':[{'declaration_id':m.ids[cell]}, {'integer':0,'format':'decimal'}]}
            batches=[rename_ops(c,g),
                [{'kind':'declare','anchor_id':m.ids[cell],'preimage':pre(cell),'name':'Limit',
                  'declaration_kind':'equ','expression':expression,'reason':'Synthetic constant'},*closeout_ops(c,g)],
                [{'kind':'replace_expression','expression_id':m.ids[operand],'preimage':pre(operand),
                  'expression':expression,'reason':'Synthetic expression'},*closeout_ops(c,g)],
                [{'kind':'reflow_data','record_ids':[m.ids[word['syntax_id']]],'preimages':[pre(word['syntax_id'])],
                  'groups':[[m.ids[operand]]],'boundaries':[{'operand_id':m.ids[operand],'name':'PointerWord','header':[]}],
                  'formats':{},'reason':'Synthetic word'},*closeout_ops(c,g)],
                [operation(data),*closeout_ops(c,g)]]
            for kind in ('extent_rows','blob_rows'):
                row={key:'Synthetic evidence' for key in artifact_edits.FIELDS[kind]}
                row.update(label='PointerWord')
                if kind=='extent_rows':row.update(expected_size='2',reason='One word')
                else:row.update(disposition='pointer_table',format='one pointer word',artifact='WORKING_NOTES.md',
                                reflow_status='not_applicable')
                batches.append([{'kind':kind,'preimage':None,'reason':'Synthetic row',
                    'changes':[{'key':'PointerWord','preimage':None,'row':row}]},*closeout_ops(c,g)])
            batches.append([{'kind':'warning_baseline','preimage':None,'reason':'Synthetic rationale',
                'entries':[{'declaration_id':m.ids[cell],'rationale':'External consumer owns this constant.'}]},
                *closeout_ops(c,g)])
            for ops in batches:
                ops[-1]['deferrals']=[{'subject':'Synthetic gap','kind':'static','revisit_condition':'Independent evidence'}]
                args={'generation':g,'operations':ops}
                self.assertNotIn('error_class',self.call('editor','preview',args),ops[0]['kind'])
                sweep('editor','preview',args)
        finally:type(self).c=original
        if os.environ.get('NESTED_ARGUMENT_SWEEP_REPORT'):
            Path(os.environ['NESTED_ARGUMENT_SWEEP_REPORT']).write_text(json.dumps(rows,indent=2)+'\n')

    def test_document_boundaries_and_corrected_lookup(self):
        # Fixed boundary list: no caller typo grants another namespace or owner.
        boundaries={
            '/etc/passwd':'absolute host path',
            'projects/sample/docs/../secret.md':'traversal',
            'projects/other/docs/reverse_engineering/WORKING_NOTES.md':'another project',
            'projects/sample/asm/sample.asm':'source, not a document',
            'projects/sample/docs/reverse_engineering/reviews/pass-1.md':'reviewer archive ownership',
        }
        for profile in ('investigator','editor','reviewer'):
            g=self.ig if profile=='investigator' else self.g
            for path,reason in boundaries.items():
                with self.subTest(profile=profile,reason=reason):
                    result=self.call(profile,'document',{'generation':g,'path':path})
                    self.assertEqual((result['error'],result['error_class']),('DOCUMENT_PATH_FORBIDDEN','terminal'))
            miss=self.call(profile,'document',{'generation':g,'path':UNKNOWN['path']})
            self.assertEqual(miss['error_class'],'correctable')
            self.assertIn('operation-reference',miss['details']['source'])
            corrected=self.call(profile,'document',{'generation':g,
                'path':'projects/sample/docs/reverse_engineering/WORKING_NOTES.md'})
            self.assertTrue(corrected['exists'])

    def test_nested_edit_and_checkpoint_mistakes_do_not_change_state(self):
        operations=rename_ops(self.ic,self.ig)
        model=self.c.editor.model(self.g); node=model.declarations['Capacity']
        operations[0].update(declaration_id=model.ids[node],old_name='Capacity',new_name='Available',
                             preimage=model.statement(node)['preimage_sha256'])
        operations[1].update(preimage=self.c.editor.state['generations'][self.g]['manifest'][self.c.editor.ledger])
        operations[1]['rows'][0].update(old_name='Capacity',new_name='Available')
        operations[2:]=closeout_ops(self.c,self.g)
        for field in ('kind','declaration_id','old_name','new_name','preimage'):
            for mistake in (('wrong-type','missing') if field=='new_name' else ('wrong-type','missing','unknown')):
                bad=copy.deepcopy(operations)
                if mistake=='missing':bad[0].pop(field)
                else:bad[0][field]={'private-invalid-value':1} if mistake=='wrong-type' else 'unknown-value'
                before=self.c.editor.state_path.read_bytes()
                with self.subTest(operation='preview',field=field,mistake=mistake):
                    result=self.call('editor','preview',{'generation':self.g,'operations':bad})
                    self.assertEqual(result.get('error_class'),'correctable',result)
                    self.assertIn(field,result['details']['field'])
                    self.assertEqual(self.c.editor.state_path.read_bytes(),before)
        corrected=self.call('editor','preview',{'generation':self.g,'operations':operations})
        self.assertIn('preview_digest',corrected)
        type(self).preview=corrected['preview_digest']
        claim={'id':'finding','kind':'unknown','subject':'Synthetic corridor','statement':'Unresolved',
               'confidence':'unknown','citations':[],'searched_sets':[],'unknowns':'Needs review','contrary':[]}
        for field in claim:
            for mistake in ('wrong-type','missing'):
                bad=copy.deepcopy(claim)
                if mistake=='missing':bad.pop(field)
                else:bad[field]={'private-invalid-value':1}
                with self.subTest(operation='checkpoint',field=field,mistake=mistake):
                    before=json.loads((self.flow.root/'state.json').read_text())
                    result=self.call('investigator','checkpoint',{'generation':self.ig,'claims':[bad],'decisions':[]})
                    self.assertEqual(result.get('error_class'),'correctable',result)
                    self.assertIn(field,result['details']['field'])
                    after=json.loads((self.flow.root/'state.json').read_text())
                    # Refusals are journaled too, but cannot stage a checkpoint
                    # or grant coverage. Keep all state except that audit row.
                    for entry in after['sessions']:
                        after['sessions'][entry]['journal']=before['sessions'][entry]['journal']
                    self.assertEqual(after,before)
        for field,value in [('citations',[{'id':{},'sha256':'0'*64}]),
                            ('searched_sets',[{}]),('decisions',[{'statement':'x','claims':[{}]}])]:
            bad=copy.deepcopy(claim);decisions=[]
            if field=='decisions':decisions=value
            else:bad[field]=value
            with self.subTest(nested=field):
                result=self.call('investigator','checkpoint',{'generation':self.ig,'claims':[bad],'decisions':decisions})
                self.assertEqual(result.get('error_class'),'correctable',result)
                self.assertIn(field,result['details']['field'])

        # IDs were nonempty strings, not trimmed prose. Keep that acceptance
        # while proving a corrected checkpoint reaches the real staging path.
        corrected=self.call('investigator','checkpoint',{'generation':self.ig,
            'claims':[{**claim,'id':' '}],
            'decisions':[{'statement':'Defer until reviewed','claims':[' ']}]})
        self.assertEqual(corrected.get('completion'),'pending_native_audit',corrected)
        self.assertTrue(corrected['staged_sha256'])


if __name__=='__main__':unittest.main()
