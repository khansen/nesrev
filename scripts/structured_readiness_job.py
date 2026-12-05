"""Response-only acquisition and representative writes for corridor readiness.

No service model, state, manifest or checkout is imported here. The caller may
compare coverage with the sealed plan, but cannot give this consumer edit IDs.
"""
from structured_readiness_contract import Source, require


STARTUP=('guidance-startup','manual-text','faq-text','intake-receipt','reference-decision')
DOCUMENTS=('TERMINOLOGY_CROSSWALK.md','MEMORY_MAP.md','WORKING_NOTES.md',
           'ONBOARDING.md','QUICK_REFERENCE.md')


def budgets(handoffs):
    return {'startup-discovery':'startup','input-discovery':'evidence',
        'startup-reference':'startup','read-recipe':'evidence','source-inputs':'evidence',
        'transition':'evidence','inventory-inputs':'lifecycle','documents':'lifecycle',
        'ledger':'lifecycle','edits':'lifecycle','review':'lifecycle','closeout':'lifecycle',
        **{'startup-'+key:'startup' for key in STARTUP},
        **{'handoff-'+key:'evidence' for key in handoffs}}


def acquire(client):
    status=client.bootstrap()
    startup={}
    for ident in STARTUP:
        startup[ident]=client.read_input(ident,'startup-'+ident)
    transition=client.contract.assemble_input(client.read_input('investigation-transition','transition'))
    handoffs={}
    for ident in client.inputs:
        if ident.startswith('investigation-handoff-'):
            handoffs[ident]=client.contract.assemble_input(client.read_input(ident,'handoff-'+ident))
    recipe_id=client.contract.assemble_input(client.read_input('investigation-read-recipe','read-recipe'))
    recipe=client.value(Source(recipe_id,()))
    records={};expressions={};root_records=[]
    for n,job in enumerate(recipe['reads']):
        arguments={key:Source(recipe_id,('reads',n,'arguments',key)) for key in job['arguments']}
        arguments['generation']=client.generation
        pages=client.pages('source-inputs',job['operation'],arguments,
            record_count=Source(recipe_id,('reads',n,'record_count')) if 'record_count' in job else None)
        if job['operation']=='input':
            for page_id in pages:
                page=client.value(Source(page_id,()))
                require(page['encoding']=='source-edit-v1','READINESS_ENCODING_UNKNOWN')
                columns=page['columns']
                for i,row in enumerate(page['records']):
                    refs={key:Source(page_id,('records',i,j)) for j,key in enumerate(columns)}
                    refs['preimage']=Source(page_id,('preimages',row[columns.index('preimage')]))
                    key=client.value(refs['record_id'])
                    require(key not in records,'READINESS_DUPLICATE_TARGET')
                    records[key]=refs
                for i,row in enumerate(page['expressions']):
                    columns=page['expression_columns']
                    refs={key:Source(page_id,('expressions',i,j)) for j,key in enumerate(columns)}
                    refs['preimage']=Source(page_id,('preimages',row[columns.index('preimage')]))
                    expressions[client.value(refs['record_id'])]=refs
        elif 'root' in job['name']:
            for page_id in pages:
                page=client.value(Source(page_id,()))
                root_records.extend(row[page['columns'].index('record_id')] for row in page['records'])
    inventory_id=None
    for i,job in enumerate(recipe.get('edit_preparation',[])):
        args={key:Source(recipe_id,('edit_preparation',i,'arguments',key)) for key in job['arguments']}
        pages=client.pages('inventory-inputs',job['operation'],{**args,'generation':client.generation})
        inventory_id=client.contract.assemble_input(pages)
    require(inventory_id is not None,'READINESS_INVENTORY_ROUTE_MISSING')
    inventory=client.value(Source(inventory_id,()))
    require(inventory['encoding']=='inventory-edit-v1','READINESS_ENCODING_UNKNOWN')
    rows=[]
    for i,_ in enumerate(inventory['records']):
        rows.append({key:Source(inventory_id,('records',i,j)) for j,key in enumerate(inventory['columns'])})
    documents=client.call('documents','documents',{'generation':client.generation})
    paths=client.contract.reference['arguments'][client.role]['document']['values']['path']['enum']
    documents_read={}
    for path in paths:
        if path.rsplit('/',1)[-1] in DOCUMENTS:
            pages=client.pages('documents','document',{'generation':client.generation,'path':path})
            documents_read[path]=pages
    require(any(path.endswith('/WORKING_NOTES.md') for path in documents_read),'READINESS_DOCUMENT_ROUTE_MISSING')
    return {'status':status,'startup':startup,'transition':transition,'handoffs':handoffs,
        'recipe':recipe_id,'records':records,'expressions':expressions,'root_records':root_records,
        'inventory':inventory_id,'inventory_rows':rows,
        'documents':documents,'documents_read':documents_read}


def sample_operations(client, job):
    """Authored rehearsal choices are explicitly synthetic and never applied to an owner checkout."""
    # Pick the first root named by the received recipe, never a fixture ID.
    recipe=client.value(Source(job['recipe'],()))
    root=next((r['arguments'].get('symbol') for r in recipe['reads'] if 'root' in r['name']),None)
    selected=next((r for r in job['records'].values() if client.value(r['kind'])=='LABEL_NODE'
                   and client.value(r['name'])==root),None)
    require(selected is not None,'READINESS_SAMPLE_LABEL_MISSING')
    inspect=client.call('ledger','inspect',{'generation':client.generation,'symbol':selected['name']})
    old_name=client.value(selected['name']);new_name='ReadinessSampleEntry'
    constant=None
    for record_id in job['root_records']:
        for expression_id in client.value(job['records'][record_id]['expressions']):
            expression=job['expressions'][expression_id]
            fields=client.value(expression['fields'])
            if fields.get('kind')=='INTEGER_NODE':
                constant=expression;break
        if constant is not None:break
    require(constant is not None,'READINESS_SAMPLE_EXPRESSION_MISSING')
    constant_anchor=next((job['records'][key] for key in job['root_records']
        if key!=client.value(selected['record_id']) and
        client.value(job['records'][key]['kind']) in ('LABEL_NODE','LOCAL_LABEL_NODE')),None)
    require(constant_anchor is not None,'READINESS_SAMPLE_BOUNDARY_MISSING')
    value=Source(constant['fields'].response,(*constant['fields'].path,'value'))
    docs=job['documents'];inventory=job['inventory']
    notes_path=next(path for path in job['documents_read'] if path.endswith('/WORKING_NOTES.md'))
    note_pages=job['documents_read'][notes_path]
    notes='\n'.join(line for page in note_pages for line in client.value(Source(page,('lines',))))+'\n'
    return [
        {'kind':'declare','reason':'Exercise an authored declaration and its bound use in one batch.',
         'anchor_id':constant_anchor['record_id'],'preimage':constant_anchor['preimage'],
         'name':'READINESS_FIXTURE_VALUE','declaration_kind':'equ','expression':{'integer':value}},
        {'kind':'replace_expression','reason':'Keep the original numeric value through a fixture declaration.',
         'expression_id':constant['record_id'],'preimage':constant['preimage'],
         'expression':{'declaration_id':'new:READINESS_FIXTURE_VALUE'}},
        {'kind':'rename','declaration_id':selected['record_id'],'old_name':selected['name'],
         'new_name':new_name,'preimage':selected['preimage']},
        {'kind':'ledger_append','path':Source(inspect,('ledger','path')),
         'preimage':Source(inspect,('ledger','sha256')),'rows':[{'old_name':selected['name'],
            'new_name':new_name,'reason':'Disposable readiness rehearsal of bound rename inputs.',
            'confidence':'high','pass_id':Source(docs,('pass_id',))}]},
        {'kind':'raw_ram_judgments','preimage':Source(inventory,('preimage',)),
         'reason':'Exercise negative judgment recording for every inspected byte.',
         'changes':[{'key':row['key'],'preimage':row['row_preimage'],
            'fields':{'status':'deferred','notes':'Disposable readiness rehearsal; semantics not decided.'}}
            for row in job['inventory_rows']]},
        {'kind':'document_write','path':Source(note_pages[0],('path',)),
         'preimage':Source(note_pages[0],('preimage',)),'reason':'Exercise the authored document path.',
         'text':notes.replace(old_name,new_name)+'\n## Readiness fixture\n\nThis disposable rehearsal tests input access, not semantic judgment.\n'},
        {'kind':'scorecard_update','pass_id':Source(docs,('pass_id',)),
         'preimage':Source(docs,('scorecard','preimage')),
         'fields':{'focus':'Disposable structured readiness rehearsal',
                   'notes':'Analogue: none (Disposable readiness fixture; no borrowed semantics adopted). '
                           'Input access and typed closeout exercise; no semantic pass is claimed.'}},
        {'kind':'closeout','pass_id':Source(docs,('pass_id',)),
         'deferrals_preimage':Source(docs,('deferrals','preimage')),'rework_items':0,
         'deferrals':[{'kind':'static','subject':'Rehearsal scope '+client.value(selected['record_id']),
            'revisit_condition':'Discard fixture changes and complete semantic review before any live application.'}],
         'learning':'_None._'}]


def edit_sample(client, job):
    preview=client.call('edits','preview',{'generation':client.generation,
                                        'operations':sample_operations(client,job)})
    digest=Source(preview,('preview_digest',))
    pages=client.pages('edits','preview_page',{'generation':client.generation,'preview_digest':digest})
    confirmed=client.call('edits','confirm',{'generation':client.generation,'preview_digest':digest})
    candidate=Source(confirmed,('candidate',))
    validation=client.call('edits','validate',{'cid':candidate})
    status=client.call('edits','candidate_status',{'cid':candidate})
    published=client.call('edits','publish',{'cid':candidate})
    return {'preview':preview,'preview_pages':pages,'confirmation':confirmed,
            'validation':validation,'candidate_status':status,'publication':published}


def review_sample(client):
    status=client.bootstrap()
    for ident in STARTUP:client.read_input(ident,'startup-'+ident)
    transition=client.contract.assemble_input(client.read_input('investigation-transition','transition'))
    handoffs={ident:client.contract.assemble_input(client.read_input(ident,'handoff-'+ident))
        for ident in client.inputs if ident.startswith('investigation-handoff-')}
    state=client.value(Source(status,()))
    require(state.get('handoff',{}).get('coverage',{}).get('required_edges'),
            'READINESS_REVIEW_EDGE_MISSING')
    pages=[]
    for n,_ in enumerate(state['handoff']['coverage']['required_edges']):
        base=('handoff','coverage','required_edges',n)
        pages.extend(client.pages('review','review',{
            'base_generation':Source(status,(*base,0)),
            'generation':Source(status,(*base,1)),'ticket':Source(status,(*base,1))}))
    inventory=client.contract.assemble_input(client.read_input('investigation-inventory-targets','inventory-inputs'))
    documents=client.call('review-documents','documents',{'generation':client.generation})
    paths=client.contract.reference['arguments']['reviewer']['document']['values']['path']['enum']
    for path in paths:
        if path.rsplit('/',1)[-1] in DOCUMENTS:
            client.pages('review-documents','document',{'generation':client.generation,'path':path})
    approval=client.call('review-verdict','approve',{'ticket':Source(status,('ticket',)),
        'report':'Verdict: APPROVED\n\nDisposable scripted input-access rehearsal only. '
                 'This verdict is not an independent semantic judgment and cannot authorize a live pass.\n\n'
                 '## Learning Candidates\n\n_None._'})
    return {'transition':transition,'handoffs':handoffs,'pages':pages,'inventory':inventory,
            'documents':documents,'approval':approval}
