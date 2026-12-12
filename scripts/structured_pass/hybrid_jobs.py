"""Fixed project wrappers in disposable service scratch; never a command shell."""
import json
from pathlib import Path
import shutil
import subprocess
import time
import uuid

from . import gate_environment, hybrid_facts as facts, service as common, verification_policy

NAMES = ('project-inventory', 'project-next-pass', 'project-verify',
         'project-process-check', 'project-docs-check')


def run(editor, generation, name):
    facts.refuse(isinstance(name,str) and name in NAMES, 'REQUEST_SCHEMA', 'name', list(NAMES))
    with editor.transaction(write=True):
        facts.refuse(generation == editor.state['current'], 'FACT_STALE', 'generation', 'status.generation')
        editor.model(generation)
        if shutil.disk_usage(editor.root).free < editor.minimum_free_bytes:
            raise ValueError('INSUFFICIENT_DISK_SPACE')
        record = editor.state['generations'][generation]
        ident = uuid.uuid4().hex
        folder = editor.root/'jobs'/ident
        folder.mkdir(parents=True)
        checkout = folder/'checkout'
        env = gate_environment.environment(editor.state['gate_toolchain'],folder/'gate-tmp')
        started = time.monotonic()
        try:
            subprocess.run([editor.state['gate_toolchain']['executables']['git'],'clone','-q','--shared',
                            '--no-checkout',editor.state['clone_seed'],str(checkout)],env=env,check=True,
                           stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=60)
            common.git(checkout,'checkout','--detach',editor.fixture['base_commit'],env=env)
            for path in set(editor.state['paths'])-record['manifest'].keys():
                (checkout/path).unlink(missing_ok=True)
            for path in [*record['manifest'],editor.reference]:
                destination = checkout/path
                destination.parent.mkdir(parents=True,exist_ok=True)
                shutil.copy2(Path(record['checkout'])/path,destination)
            if name == 'project-verify' and editor.verification_policy is not None:
                result = verification_policy.run(checkout,editor.slug,folder,env,editor.verification_policy)
            else:
                log = folder/(name+'.log')
                with log.open('wb') as stream:
                    completed = subprocess.run([editor.state['gate_toolchain']['executables']['make'],name,
                        'PROJECT='+editor.slug],cwd=checkout,env=env,stdout=stream,stderr=subprocess.STDOUT,timeout=300)
                result = {'exit_code':completed.returncode,'log_sha256':common.producer.sha(log)}
            artifacts = {}
            cache = checkout/editor.project/'docs/reverse_engineering/inventory/pass'
            if cache.is_dir():
                for path in sorted(cache.iterdir()):
                    if path.is_file() and path.suffix in ('.json','.md'):
                        destination=folder/'artifacts'/path.name
                        destination.parent.mkdir(exist_ok=True)
                        shutil.copy2(path,destination)
                        artifacts[path.name]=common.producer.sha(destination)
            receipt={'job_id':ident,'generation':generation,'name':name,
                'seconds':time.monotonic()-started,'result':result,'artifacts':artifacts,
                'scope':'Disposable wrapper outputs; not current facts, a publication or application.'}
            common.write_json(folder/'receipt.json',receipt)
            return receipt
        finally:
            shutil.rmtree(checkout,ignore_errors=True)


def read(editor, job_id, artifact=None, offset=0, limit=80):
    from . import paging
    facts.refuse(isinstance(job_id,str) and len(job_id)==32 and all(c in '0123456789abcdef' for c in job_id),
                 'REQUEST_SCHEMA','job_id','job.job_id')
    folder=editor.root/'jobs'/job_id
    facts.refuse((folder/'receipt.json').is_file(),'REQUEST_SCHEMA','job_id','completed job.job_id')
    receipt=json.loads((folder/'receipt.json').read_text())
    if artifact is None:
        path=folder/(receipt['name']+'.log');expected=receipt['result']['log_sha256']
    else:
        facts.refuse(isinstance(artifact,str) and artifact in receipt['artifacts'],
                     'REQUEST_SCHEMA','artifact',list(receipt['artifacts']))
        path=folder/'artifacts'/artifact;expected=receipt['artifacts'][artifact]
    if common.producer.sha(path)!=expected:raise ValueError('FACT_STORE_CHANGED')
    lines=path.read_text().splitlines()
    paging.validate(offset,limit,80);paging.integer(offset,'offset',0,len(lines))
    return {'job_id':job_id,'generation':receipt['generation'],'artifact':artifact,
            'sha256':expected,'offset':offset,'lines':lines[offset:offset+limit],
            'total_lines':len(lines),'next_offset':offset+limit if offset+limit<len(lines) else None}
