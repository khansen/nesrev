"""Offline corridor rehearsal in a fresh disposable restoration; no native clients."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

import structured_editor_resume as resume
from structured_editor_readiness import Budget, Client, Source, Transport
from structured_readiness_contract import require, canonical
from structured_readiness_job import acquire, budgets, edit_sample, review_sample
from structured_readiness_obligations import bind, table


def digest(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def code_pins(code):
    scripts=Path(code)/'scripts'
    paths=[*scripts.glob('structured_readiness*.py'),scripts/'structured_editor_readiness.py',
           scripts/'structured_editor_resume.py',scripts/'structured_retention.py',
           scripts/'structured_pass_bridge.py',*sorted((scripts/'structured_pass').glob('*.py'))]
    return {str(p.relative_to(code)):digest(p) for p in paths}


def apply_disposable(flow, repository, output):
    from structured_pass import application
    target=output/'application'
    require(not target.exists() and target.resolve().is_relative_to(output.resolve()),
            'READINESS_DISPOSABLE_TARGET_REQUIRED')
    def git(*args):
        return subprocess.check_output(['/usr/bin/git',*args],stderr=subprocess.STDOUT,text=True)
    git('clone','--shared','--no-checkout','--local',str(Path(repository).resolve()),str(target))
    base=flow.controller.editor.fixture['base_commit']
    git('-C',str(target),'checkout','-B','projects',base)
    # The local clone writes its own objects and refs; source objects stay read-only.
    git('-C',str(target),'config','gc.auto','0')
    state=flow.controller.editor.state
    source=Path(state['generations'][state['pass_start_generation']]['checkout'])
    reference=flow.controller.editor.reference
    (target/reference).parent.mkdir(parents=True,exist_ok=True)
    shutil.copy2(source/reference,target/reference)
    preview=application.apply(flow.controller.root,target,commit=False)
    applied=application.apply(flow.controller.root,target,commit=True)
    require(applied['status']=='committed','READINESS_APPLICATION_INCOMPLETE')
    return {'preview':preview,'result':applied,'target':str(target),
            'entry_point':'application.apply; native pair-launcher acceptance is separate'}


def run(config, output, *, code=None):
    code=Path(code or Path(__file__).resolve().parents[1]).resolve()
    output=Path(output).resolve()
    require(not output.exists(),'READINESS_OUTPUT_EXISTS')
    output.mkdir(parents=True)
    start=time.time();report={'schema':'editor-readiness-v1','passed':False,
        'native_invocations':0,'provider_calls':0,'code':code_pins(code),'roles':{}}
    clients={};transports=[]
    report['inputs']={key:{'path':str(Path(value).resolve()),'sha256':digest(value)}
        for key,value in config.items() if key in ('inspection','task','editor_price','reviewer_price')}
    try:
        evidence=resume.read(config['inspection'])
        previous=resume.read(Path(evidence['session'])/'editor/state.json')['reader_hashes']
        prepared=output/'prepared'
        if previous==resume.service.reader_hashes():resume.restore(prepared,evidence)
        else:resume.restore_inventory_delivery(prepared,evidence,config['previous_code'])
        record,flow=resume.verify_restoration(prepared/'resume.json')
        editor_price=resume.read(config['editor_price']);reviewer_price=resume.read(config['reviewer_price'])
        from structured_pass import editor_admission
        actual=editor_admission.measure(flow,editor_price['startup_ids'])
        current={k:editor_price['artifacts'][k] for k in editor_price['previous_artifacts']}
        price=editor_admission.bound_price(editor_price['baseline'],actual,editor_price['artifacts']['budget'],
            editor_price['initial_basis'],current,editor_price['previous_artifacts'])
        report['delivery_price']=price['price']
        require(price['price']['passed'],'READINESS_ADMISSION_FAILED')
        resume.save(output/'DELIVERY_PRICE.json',{**price,'actual_calls':actual,
            'qualification':'Unchanged role prompts; a launch still needs fresh bound admission.'})
        expected_records=set(flow.config['edit_targets'])
        expected_addresses=set(flow.config['inventory']['ram_addresses'])
        report['binding']={'generation':flow.config['catalog']['binding']['generation'],
            'plan_sha256':resume.sha(flow.root/'plan.json'),'catalog_sha256':flow.config['catalog']['sha256'],
            'transition':record['transition'],'task_sha256':digest(config['task']),
            'editor_instructions':editor_price['artifacts']['instructions'],
            'editor_message':editor_price['artifacts']['message'],
            'reviewer_prompt':reviewer_price['artifacts']['prompt'],
            'editor_budget':editor_price['artifacts']['budget'],
            'reviewer_budget':reviewer_price['artifacts']['budget']}
        transport=Transport(prepared/'session','implementer',code);transports.append(transport)
        editor=Client(transport,'implementer',Budget(price['price']['allowance_bytes'],budgets(
            ['investigation-handoff-'+entry['id'] for entry in flow.config['partitions']['entries']])))
        clients['editor']=editor
        job=acquire(editor)
        delivered={int(editor.value(row['key']),16) for row in job['inventory_rows']}
        require(set(job['records'])==expected_records and delivered==expected_addresses,
                'READINESS_INPUT_COVERAGE_INCOMPLETE')
        report['coverage']={'records':sorted(job['records']),'addresses':sorted(delivered),
            'required_records':sorted(expected_records),'required_addresses':sorted(expected_addresses)}
        guidance=''.join(editor.value(Source(page,('text',))) for page in job['startup']['guidance-startup'])
        obligations=bind(Path(config['task']).read_text(),guidance,editor.contract.reference)
        report['obligations']=obligations
        report['editing']=edit_sample(editor,job)
        transport=Transport(prepared/'session','reviewer',code);transports.append(transport)
        reviewer=Client(transport,'reviewer',Budget(reviewer_price['price']['allowance_bytes'],{
            **budgets(['investigation-handoff-'+entry['id'] for entry in flow.config['partitions']['entries']]),
            'review':'evidence','review-documents':'evidence',
            'inventory-inputs':'evidence','review-verdict':'lifecycle'}))
        clients['reviewer']=reviewer
        report['review']=review_sample(reviewer)
        report['closeout']=editor.call('closeout','closeout',{})
        # Reload after publication; the live editor object is only a bridge consumer.
        from structured_pass.launcher import Corridor
        flow.controller=Corridor(prepared/'session')
        report['application']=apply_disposable(flow,config['repository'],output)
        report['passed']=True
    except Exception as error:
        report['failure']={'type':type(error).__name__,'code':getattr(error,'code',str(error)),
                           'details':getattr(error,'details',None)}
        raise
    finally:
        cleanup=[]
        for transport in reversed(transports):
            try:
                transport.close()
                cleanup.append({'pid':transport.process.pid,'returncode':transport.process.returncode})
            except Exception as error:
                report['passed']=False
                cleanup.append({'pid':transport.process.pid,'error':str(error)})
        report['cleanup']=cleanup
        report['elapsed_seconds']=time.time()-start
        for role,client in clients.items():
            report['roles'][role]=client.report()
            path=output/(role+'-responses.json');resume.save(path,client.contract.responses)
            report['roles'][role]['responses_file']=path.name
            report['roles'][role]['responses_sha256']=digest(path)
        resume.save(output/'REPORT.json',report)
        if report.get('obligations'):
            (output/'OBLIGATIONS.md').write_text(table(report['obligations'],report['roles']))
    require(report['passed'],'READINESS_CLEANUP_FAILED')
    return report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    report=run(resume.read(args.config),args.output)
    print(json.dumps({'passed':report['passed'],'elapsed_seconds':report['elapsed_seconds'],
        'records':len(report['coverage']['records']),'inventory_rows':len(report['coverage']['addresses']),
        'provider_calls':0,'native_invocations':0},sort_keys=True))


if __name__=='__main__':main()
