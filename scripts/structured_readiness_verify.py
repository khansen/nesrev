"""Recheck a readiness receipt from received responses, never fixture identities."""
import hashlib
import json
from pathlib import Path

from structured_editor_readiness import Budget
from structured_readiness_contract import Contract, Source, canonical, decode_request, require
from structured_readiness_job import budgets
from structured_readiness_obligations import bind


def read(path):return json.loads(Path(path).read_bytes())
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def replay(role, report, responses, allowance):
    """Rebuild provenance and limits in response order, rejecting invented records."""
    contract=Contract(responses[0],report['role'])
    handoffs=[o['input_id'] for o in report['response_origins'] if o.get('operation')=='decoded-input'
              and o.get('input_id','').startswith('investigation-handoff-')]
    classes=budgets(handoffs)
    if role=='reviewer':classes.update({'review':'evidence','review-documents':'evidence',
        'inventory-inputs':'evidence','review-verdict':'lifecycle'})
    budget=Budget(allowance,classes)
    calls=iter(report['calls']);count=0;records=[];inventories=[];guidance=[]
    require(len(responses)==len(report['response_origins'])==len(report['response_hashes']),
            'READINESS_RESPONSE_CHANGED')
    for index,origin in enumerate(report['response_origins'][1:],1):
        if origin['operation']=='decoded-input':
            actual=contract.assemble_input(origin['responses'])
            require(actual==index and contract.responses[index]==responses[index],
                    'READINESS_RESPONSE_CHANGED')
            if origin['input_id']=='investigation-inventory-targets':inventories.append(responses[index])
        else:
            call=next(calls,None);count+=1
            require(call is not None and call['response']==index,'READINESS_CALLS_CHANGED')
            arguments,proof=contract.request(call['operation'],decode_request(call['request_template']))
            require(arguments==call['arguments'] and proof==call['argument_proof'] and
                origin=={'operation':call['operation'],'arguments':arguments},'READINESS_CALLS_CHANGED')
            query=budget.before(call['obligation'],call['operation'],arguments)
            response=responses[index]
            require(not response.get('error') and call['error'] is None and
                response['volume']['response_bytes']==call['response_bytes'],'READINESS_CALLS_CHANGED')
            raw=json.dumps({'jsonrpc':'2.0','id':count+1,'method':'tools/call',
                'params':{'name':'operation','arguments':{'operation':call['operation'],'arguments':arguments}}})+'\n'
            require(len(raw.encode())==call['request_bytes'],'READINESS_CALLS_CHANGED')
            budget.after(call['obligation'],query,call['request_bytes'],call['response_bytes'])
            require(contract.record(response,origin)==index,'READINESS_RESPONSE_CHANGED')
            if response.get('encoding')=='source-edit-v1':
                column=response['columns'].index('record_id')
                records.extend(row[column] for row in response['records'])
            if call['operation']=='input' and arguments.get('input_id')=='guidance-startup':
                guidance.append(index)
        require(contract.digests[index]==report['response_hashes'][index], 'READINESS_RESPONSE_CHANGED')
    require(next(calls,None) is None and budget.report()==report['budget'],'READINESS_CALLS_CHANGED')
    require(report['transport_calls']==[{'request':{'operation':c['operation'],'arguments':c['arguments']},
        'request_bytes':c['request_bytes'],'response_bytes':c['response_bytes']} for c in report['calls']],
        'READINESS_UNCHECKED_DISPATCH')
    require(inventories and guidance,'READINESS_INPUT_COVERAGE_INCOMPLETE')
    pages=[responses[i] for i in guidance];text='';offset=0
    for page in pages:
        require(page['offset']==offset,'READINESS_INPUT_INCOMPLETE')
        text+=page['text'];offset+=len(page['text'])
    require(pages[-1]['next_offset'] is None and hashlib.sha256(text.encode()).hexdigest()==pages[0]['sha256'],
            'READINESS_INPUT_INCOMPLETE')
    inventory=inventories[0]
    key=inventory['columns'].index('key')
    return {'records':records,'addresses':[int(row[key],16) for row in inventory['records']],
            'guidance':text,'reference':contract.reference,'budget':budget.report(),
            'decoded_inputs':{origin['input_id'] for origin in contract.origins
                              if origin.get('operation')=='decoded-input'}}


def verify(path, *, code, task, plan, editor_price, reviewer_price):
    from structured_readiness_runner import code_pins
    path=Path(path).resolve();report=read(path)
    require(report['schema']=='editor-readiness-v1' and report['passed'] and
            report['native_invocations']==report['provider_calls']==0,'READINESS_NOT_PASSED')
    require(report['code']==code_pins(Path(code).resolve()),'READINESS_CODE_CHANGED')
    require(report['binding']['task_sha256']==sha(task),'READINESS_TASK_CHANGED')
    configuration=read(plan)
    require(report['binding']['plan_sha256']==sha(plan) and
            report['binding']['catalog_sha256']==configuration['catalog']['sha256'],
            'READINESS_PLAN_CHANGED')
    prices={'editor':read(editor_price),'reviewer':read(reviewer_price)}
    require(all(p['price']['passed'] for p in prices.values()),'READINESS_ADMISSION_FAILED')
    require(prices['editor']['price']['estimated_tokens']>=report['delivery_price']['estimated_tokens'],
            'READINESS_PRICE_STALE')
    require(report['binding']['editor_budget']==prices['editor']['artifacts']['budget'] and
            report['binding']['reviewer_budget']==prices['reviewer']['artifacts']['budget'],
            'READINESS_BUDGET_CHANGED')
    require(report['binding']['editor_instructions']==prices['editor']['artifacts']['instructions'] and
            report['binding']['editor_message']==prices['editor']['artifacts']['message'] and
            report['binding']['reviewer_prompt']==prices['reviewer']['artifacts']['prompt'],
            'READINESS_PROMPT_CHANGED')
    actual={}
    for role in ('editor','reviewer'):
        record=report['roles'][role];relative=Path(record['responses_file'])
        require(not relative.is_absolute() and len(relative.parts)==1,'READINESS_RESPONSE_CHANGED')
        received=path.parent/relative
        require(sha(received)==record['responses_sha256'],'READINESS_RESPONSE_CHANGED')
        actual[role]=replay(role,record,read(received),prices[role]['price']['allowance_bytes'])
    expected_records=sorted(configuration['edit_targets'])
    expected_bytes=sorted(configuration['inventory']['ram_addresses'])
    required_inputs={'investigation-transition',*(
        'investigation-handoff-'+entry['id'] for entry in configuration['partitions']['entries'])}
    require(all(required_inputs<=role['decoded_inputs'] for role in actual.values()),
            'READINESS_INPUT_COVERAGE_INCOMPLETE')
    require(sorted(actual['editor']['records'])==expected_records and
            sorted(actual['editor']['addresses'])==expected_bytes and
            sorted(actual['reviewer']['addresses'])==expected_bytes,'READINESS_INPUT_COVERAGE_INCOMPLETE')
    require(report['coverage']=={'records':expected_records,'addresses':expected_bytes,
        'required_records':expected_records,'required_addresses':expected_bytes},'READINESS_INPUT_COVERAGE_INCOMPLETE')
    obligations=bind(Path(task).read_text(),actual['editor']['guidance'],actual['editor']['reference'])
    require(obligations==report['obligations'],'READINESS_OBLIGATIONS_CHANGED')
    require(actual['reviewer']['guidance']==actual['editor']['guidance'],'READINESS_OBLIGATIONS_CHANGED')
    editor_calls=report['roles']['editor']['calls'];review_calls=report['roles']['reviewer']['calls']
    require({'preview','confirm','validate','publish','closeout'}<=set(c['operation'] for c in editor_calls) and
            {'review','approve'}<=set(c['operation'] for c in review_calls),'READINESS_LIFECYCLE_INCOMPLETE')
    require(report['application']['result']['status']=='committed' and
            report['application']['preview']['paths']==report['application']['result']['paths'] and
            report['cleanup'] and all(r.get('returncode')==0 for r in report['cleanup']),
            'READINESS_LIFECYCLE_INCOMPLETE')
    return {'schema':'editor-readiness-check-v1','passed':True,'report_sha256':sha(path),
            'records':len(expected_records),'inventory_rows':len(expected_bytes),
            'argument_proofs':sum(len(c['argument_proof']) for r in report['roles'].values() for c in r['calls']),
            'budgets':{role:value['budget'] for role,value in actual.items()}}


def packet_check(root, manifest, *, code=None):
    """A proposed application packet must seal a current, replayable rehearsal."""
    binding=manifest.get('readiness')
    require(isinstance(binding,dict) and set(binding)=={'report','task','plan','editor_price','reviewer_price'},
            'READINESS_REQUIRED')
    root=Path(root).resolve();locations={}
    for key,name in binding.items():
        path=Path(name)
        if path.is_absolute():
            require(name in manifest['external_pins'],'READINESS_PIN_MISSING')
            expected=manifest['external_pins'][name]
        else:
            require('..' not in path.parts and name in manifest['files'],'READINESS_PIN_MISSING')
            expected=manifest['files'][name];path=root/path
        require(sha(path)==expected,'READINESS_PIN_CHANGED');locations[key]=path
    report=read(locations['report'])
    for role in report['roles'].values():
        path=locations['report'].parent/role['responses_file']
        name=str(path)
        relative=str(path.relative_to(root)) if path.is_relative_to(root) else None
        require(manifest['external_pins'].get(name,manifest['files'].get(relative))==sha(path),
                'READINESS_PIN_MISSING')
    return verify(locations.pop('report'),code=code or Path(__file__).resolve().parents[1],**locations)
