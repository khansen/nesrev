"""One bounded corridor controller: edit, gates, publication, review and archive.

The coordinator and its fixed-role bridges run outside source-free native client
workspaces. This controller uses an operator-pinned project and exposes only supported operations.
"""
import json
from contextlib import contextmanager
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
from . import paging
from .rename_service import RenameService
from . import operation_contract as contract
from . import service as common
from . import mixed_documents as mixed
from .structured_handoff import windows,require
from . import structured_handoff
from . import guidance
from . import investigation
from .publication import immutable_file
from .verdict_bridge import Bridge
from .retained_service import RetainedReviewService
import process_friction
import agent_review

SCRIPTS=str(Path(process_friction.__file__).resolve().parent)
RETRYABLE={'VALIDATION_IN_PROGRESS','REVIEW_STATE_BUSY','REVIEW_RESTORE_IN_PROGRESS','HEAVY_RUN_IN_PROGRESS'}
ERRORS=frozenset('''CORRIDOR_NOT_PUBLISHED CORRIDOR_NOT_STARTED CORRIDOR_CONFIG_CHANGED
    CORRIDOR_RUN_CHANGED CORRIDOR_WRAPPER_REQUIRED REVIEWER_ONLY
    REVIEW_COVERAGE_INCOMPLETE CLOSEOUT_EVIDENCE_UNAVAILABLE HEAD_OWNED_BY_PUBLISHER
    BRIDGE_RUN_CHANGED PUBLISHER_BASE_MISMATCH PUBLISHER_STATE_UNAVAILABLE
    PUBLISHER_STORE_MISMATCH PUBLISHER_HEAD_MISMATCH PASS_BASE_NOT_ANCESTOR
    VERDICT_OUTSIDE_PASS CORRIDOR_OUTSIDE_PASS CORRIDOR_ROLE_INVALID REVIEW_ARCHIVE_EXISTS
    APPLICATION_APPROVAL_CHANGED CLOSEOUT_ALREADY_APPLIED REVIEW_NOT_AWAITING_REPAIR
    REVIEW_ROUNDS_EXHAUSTED'''.split())
common.PUBLIC_ERROR_CODES|=ERRORS|frozenset(RETRYABLE)|investigation.ERRORS


class Corridor:
    def __init__(self,root):
        self.root=Path(root).resolve()
        self.config=json.loads((self.root/'session.json').read_text())
        require(self.config['schema']=='corridor-session-v1','CORRIDOR_CONFIG_CHANGED')
        require('project_profile' in self.config,'PROJECT_PROFILE_INVALID')
        editor_class=RenameService
        if 'project_profile' in self.config:
            from .current_project import service_class
            editor_class=service_class(self.config['project_profile'],self.config['project_profile_sha256'])
        if self.config.get('interface') == 'hybrid-v1':
            from .hybrid_service import service_class
            editor_class = service_class(editor_class)
        require(self.config.get('interface') in (None, 'hybrid-v1'), 'CORRIDOR_CONFIG_CHANGED')
        self.editor=editor_class(self.root/'editor')
        self.review_sessions={}

    @classmethod
    def initialize(cls,root,base,capture,store,*,run_id,objective,project_profile=None,interface=None):
        root=Path(root).resolve();root.mkdir(parents=True,exist_ok=False)
        require(project_profile is not None,'PROJECT_PROFILE_INVALID')
        editor_class=RenameService
        if project_profile is not None:
            from .current_project import service_class
            editor_class=service_class(project_profile)
        require(interface in (None, 'hybrid-v1'), 'CORRIDOR_CONFIG_CHANGED')
        if interface == 'hybrid-v1':
            from .hybrid_service import service_class
            editor_class = service_class(editor_class)
        editor=editor_class.initialize(root/'editor',base,capture,base,retention_root=store)
        require(isinstance(objective,str) and bool(objective.strip()),'REQUEST_SCHEMA')
        with editor.transaction(write=True):
            editor.state['corridor']={'run_id':run_id,'objective':objective,
                'pass_start_generation':editor.state['pass_start_generation'],
                'pass_id':editor.document_pass_id()}
            editor.save()
        coordinator=root/'handoff';coordinator.mkdir()
        subprocess.run(['/usr/bin/git','init','-q',str(coordinator)],check=True)
        subprocess.run(['/usr/bin/git','-C',str(coordinator),'-c','user.name=Fixture',
            '-c','user.email=fixture@example.invalid','-c','commit.gpgsign=false','commit','-q',
            '--allow-empty','-m','Isolated corridor coordinator'],check=True)
        config={'schema':'corridor-session-v1','run_id':run_id,'objective':objective,
                'project':editor.slug,'pass_id':editor.document_pass_id(),'store':str(Path(store).resolve()),
                'pass_start_generation':editor.state['pass_start_generation']}
        if interface is not None:config['interface'] = interface
        if project_profile is not None:
            config.update(project_profile=str(Path(project_profile).resolve()),
                          project_profile_sha256=common.producer.sha(Path(project_profile)))
        common.write_json(root/'session.json',config)
        for role in ('implementer','reviewer'):
            common.write_json(root/(role+'-verdicts.json'),{'root':str(coordinator),'role':role,
                'run_id':run_id,'scripts':SCRIPTS})
        return cls(root)

    def checked_editor(self):
        self.editor.reload()
        start=self.editor.state['pass_start_generation']
        require(start==self.config['pass_start_generation'] and
            self.editor.state['corridor']['run_id']==self.config['run_id'], 'CORRIDOR_RUN_CHANGED')
        require(self.editor.state['corridor']['pass_id']==self.config['pass_id'] and
            self.editor.state['retention']['root']==self.config['store'],'CORRIDOR_CONFIG_CHANGED')
        return self.editor.state

    def verdicts(self,role):return Bridge(self.root/(role+'-verdicts.json'))

    def error_context(self,cid=None):return self.editor.error_context(cid)

    def ensure_handoff(self):
        with self.editor.transaction():
            state=self.checked_editor()
            current=state['generations'][state['current']].get('artifact')
            if current is None:return None
            base=state['generations'][state['pass_start_generation']]['artifact']['artifact_id']
            if not (self.root/'handoff/.agents/current.json').exists():
                command=[sys.executable,'-B',str(HERE.parent/'agent_review.py'),'--repo',str(self.root/'handoff'),
                    'init-structured','--project',self.config['project'],'--run-id',self.config['run_id'],
                    '--store',self.config['store'],'--base-artifact',base,'--head-artifact',current['artifact_id'],
                    '--reviewer','corridor-reviewer','--editor-state',str(self.editor.state_path)]
                result=subprocess.run(command,env={**os.environ,'PYTHONPATH':SCRIPTS,'PYTHONDONTWRITEBYTECODE':'1'},
                                      capture_output=True,text=True)
                if result.returncode:
                    code=result.stderr.strip().removeprefix('error: ')
                    raise ValueError(code)
            return current['artifact_id']

    def status(self,role):
        current_ticket=self.ensure_handoff()
        # Never decide approval from the saved current.json status.
        handoff=self.verdicts(role).command('status','--json') if current_ticket else None
        state=self.checked_editor();generation=state['current']
        return {'generation':generation,'run_id':self.config['run_id'],'objective':self.config['objective'],
                'pass_id':self.config['pass_id'],'pass_start_generation':state['pass_start_generation'],
                'ticket':current_ticket,'handoff':handoff,
                'verification_policy':self.editor.verification_policy,
                'scope':'Current project corridor; no quality verdict until independent review.'}

    def guidance(self,args):
        common.schema(args,*contract.CORRIDOR['guidance'])
        state=self.checked_editor()
        return self.generation_read('guidance',{'generation':state['current'],**args})

    def review(self,args):
        common.schema(args,*contract.CORRIDOR['review'])
        status=self.status('reviewer');require(status['handoff'] is not None,'CORRIDOR_NOT_PUBLISHED')
        known=status['handoff']['coverage']['required_edges']
        contract.value(any(args['ticket']==edge[1] for edge in known), 'ticket',
            {'source':'status.handoff.coverage.required_edges[].1'})
        window=windows.window(self.config['store'],args['ticket'])
        require(all(edge in known for edge in window['edges']),'CORRIDOR_OUTSIDE_PASS')
        session=self.review_sessions.get(args['ticket'])
        if session is None:
            directory=self.root/'review-cache'/args['ticket']
            session=RetainedReviewService(directory) if directory.exists() else RetainedReviewService.from_publication(
                directory,self.config['store'],args['ticket'])
            self.review_sessions[args['ticket']]=session
        return session.review(args['generation'],args['base_generation'],args.get('offset',0),args.get('limit',1))

    def document(self,args):
        return self.generation_read('document',args)

    def generation_read(self,operation,args,role='reviewer'):
        specs = contract.RENAME
        common.schema(args,*specs[operation])
        generation=args['generation']
        require(isinstance(generation,str),'REQUEST_SCHEMA')
        with self.editor.transaction():
            state=self.checked_editor()
            if generation.startswith('E-'):
                # Accept only artifacts on this pass's published ancestry. Do not
                # turn a read request into arbitrary retained-store access.
                current=state['current']
                while current is not None:
                    record=state['generations'][current]
                    if record.get('artifact',{}).get('artifact_id')==generation:break
                    if current==state['pass_start_generation']:current=None;break
                    current=record['base']
                require(current is not None,'UNKNOWN_GENERATION')
            else:current=generation
            if operation=='search':
                return self.editor.search(**{**args,'generation':current},public_generation=generation)
            if operation=='evidence' and args['view'] in ('ram_compact','ram_shared','ram_summary','ram_set'):
                return self.editor.evidence_query(**{**args,'generation':current},public_generation=generation)
            if operation=='input' and role=='implementer':
                from . import declared_inputs
                return declared_inputs.implementer_read(self.editor.model(current).capture,
                    **{**args,'generation':generation})
            result=self.editor.dispatch(operation,{**args,'generation':current},'reviewer')
            return {**result,'generation':generation}

    @contextmanager
    def approved_state(self):
        require(self.ensure_handoff() is not None,'CORRIDOR_NOT_PUBLISHED')
        root=self.root/'handoff'
        # Verdicts use this same lock order. Application retains this context
        # through the commit, including archive creation and retry preparation.
        with structured_handoff.transaction(root):
            review=agent_review.read_state(root);config=review['structured_review']
            require(review['run_id']==self.config['run_id'] and
                    Path(config['editor_state']).resolve()==self.editor.state_path.resolve(),
                    'APPLICATION_APPROVAL_CHANGED')
            with structured_handoff.published_head(config) as head:
                if head!=config['pass_head']:structured_handoff.advance(agent_review,root,review,head)
                status=structured_handoff.result(agent_review,root,review)
                require(status['status']=='APPROVED' and status['coverage']['coverage_complete'],
                        'REVIEW_COVERAGE_INCOMPLETE')
                yield review,status

    def closeout(self):
        with self.approved_state() as (review,status):
            return self._closeout(review,status)

    def _closeout(self,review,status):
        state=self.checked_editor();record=state['generations'][state['current']]
        head=record['artifact']['artifact_id']
        require(head==status['coverage']['pass_head'],'STALE_GENERATION')
        self.editor.model(state['current'])
        receipt=Path(record['capture'])/'closeout.json'
        require(receipt.is_file(),'CLOSEOUT_EVIDENCE_UNAVAILABLE')
        writer=json.loads(receipt.read_text())
        expected_verify = 'pass'
        evidence = writer['gate'].get('verification')
        if self.editor.verification_policy is not None:
            from . import verification_policy, gate_environment
            env = gate_environment.environment(state['gate_toolchain'], self.editor.root/'gate-tmp')
            require(evidence is not None, 'CLOSEOUT_EVIDENCE_UNAVAILABLE')
            verification_policy.check_evidence(evidence, self.editor.verification_policy,
                (Path(record['checkout'])/self.editor.source).read_bytes(), env)
            expected_verify = verification_policy.expected_scorecard(evidence)
        require(writer['gate']['exit_code']==0 and writer['closed_row']['verify']==expected_verify
                and writer['closed_row']['docs_check']=='pass','CLOSEOUT_EVIDENCE_UNAVAILABLE')
        root=self.root/'handoff'
        answer,data=structured_handoff.archive_document(agent_review,root,review,self.config['pass_id'])
        from . import learning
        learning_pin, learning_bundle = learning.freeze(self, review)
        data += learning.archive_section(learning_bundle)
        if evidence is not None:
            data += ('\n## Service verification\n\n' +
                'Verification: ' + expected_verify + '. This is a semantic-pass result, not a maturity assessment.\n' +
                'Starting counts: ' + json.dumps(evidence['before'], sort_keys=True) + '\n' +
                'Final counts: ' + json.dumps(evidence['after'], sort_keys=True) + '\n' +
                'Source SHA-256: ' + evidence['source_sha256'] + '\n').encode()
        archive=root/answer['archive'];history=agent_review.run_dir(root,review)/'closeouts'
        journal=self.root/'application.json'
        if journal.exists():
            pending=json.loads(journal.read_text())
            require(pending.get('paths',{}).get(answer['archive'])==common.digest(data),
                    'CLOSEOUT_ALREADY_APPLIED')
        if archive.exists() and archive.read_bytes()!=data:
            # Once application starts, its exact archive is part of the approved
            # write set. Earlier unapplied snapshots can be superseded safely.
            old=archive.read_bytes();saved=history/(common.digest(old)+'.md')
            require(saved.is_file() and saved.read_bytes()==old,'REVIEW_ARCHIVE_EXISTS')
        snapshot=history/(common.digest(data)+'.md')
        immutable_file(snapshot,data)
        if not archive.exists() or archive.read_bytes()!=data:
            archive.parent.mkdir(parents=True,exist_ok=True)
            temporary=None
            try:
                with tempfile.NamedTemporaryFile(dir=archive.parent,delete=False) as stream:
                    temporary=Path(stream.name);stream.write(data);stream.flush();os.fsync(stream.fileno())
                temporary.replace(archive)
            finally:
                if temporary is not None and temporary.exists():temporary.unlink()
        require(head==answer['coverage']['pass_head'],'STALE_GENERATION')
        answer={**answer,'learning_sources':learning_pin,'wrapper_receipt_sha256':common.digest(receipt.read_bytes()),
                'archive_sha256':common.digest(data),'archive_snapshot':str(snapshot.relative_to(root)),
                'closed_generation':state['current'],'application':'Not applied or committed to the user checkout'}
        common.write_json(self.root/'closed.json',answer)
        return answer

    def dispatch(self,operation,arguments,role):
        if self.config.get('interface') == 'hybrid-v1':
            from .hybrid_interface import dispatch
            return dispatch(self, operation, arguments, role)
        return self._dispatch(operation, arguments, role)

    def _dispatch(self,operation,arguments,role):
        require(role in ('implementer','reviewer'),'CORRIDOR_ROLE_INVALID')
        require(isinstance(operation,str) and isinstance(arguments,dict),'REQUEST_SCHEMA')
        state=self.checked_editor()
        gate=state.get('investigation_gate')
        if gate and not gate.get('editing_admitted') and operation in (
                'preview','confirm','validate','publish','start_chain','reready','closeout',
                'approve','request-changes'):
            raise ValueError('INVESTIGATION_READ_ONLY')
        if operation in ('approve','request-changes'):
            require(role=='reviewer','REVIEWER_ONLY')
            require(self.ensure_handoff() is not None,'CORRIDOR_NOT_PUBLISHED')
            return self.verdicts(role).dispatch({'operation':operation,'arguments':arguments})
        if operation in ('preview','confirm','validate','publish','start_chain','reready','closeout'):
            require(role=='implementer','REVIEWER_MUTATION_DENIED')
        if operation=='status':
            common.schema(arguments,*contract.BASE['status'])
            answer=self.status(role)
            if gate and gate.get('editing_admitted'):
                from .investigation_workflow import Workflow
                inputs=Workflow(gate['root'],self).editor_inputs()
                answer['investigation']={'verification':inputs['investigation-transition'],
                    'input_ids':list(inputs),
                    'reading_rule':'Read investigation-read-recipe completely before evidence reads; follow its arguments and paging rule.',
                    'binding':'Frozen pre-edit evidence; proposed names still require local revalidation.'}
            return answer
        if operation=='review_report':
            require(self.ensure_handoff() is not None,'CORRIDOR_NOT_PUBLISHED')
            return self.verdicts(role).dispatch({'operation':operation,'arguments':arguments})
        if operation=='review':return self.review(arguments)
        if operation=='document':return self.document(arguments)
        if gate and gate.get('editing_admitted') and operation in ('inputs','input'):
            from .investigation_workflow import Workflow, input_page
            from . import declared_inputs, evidence_views
            common.schema(arguments,*contract.corridor()[operation])
            generation=arguments['generation']
            require(generation==self.editor.state['current'],'STALE_GENERATION')
            inputs=Workflow(gate['root'],self).editor_inputs()
            if operation=='inputs':
                capture=self.editor.model(generation).capture
                items=[declared_inputs.metadata(i) for i in declared_inputs.load(capture)['items']]
                items.extend({'id':key,'kind':'investigation','generation':generation,
                              'sha256':investigation.identity(value)} for key,value in inputs.items())
                return {'generation':generation,**evidence_views.page(items,arguments.get('offset',0),arguments.get('limit',12))}
            if isinstance(arguments['input_id'],str) and arguments['input_id'].startswith('investigation-'):
                key=arguments['input_id'];require(key in inputs,'INPUT_UNKNOWN')
                if key=='investigation-edit-targets':
                    return Workflow(gate['root'],self).editor_records(arguments.get('offset',0),arguments.get('limit',40))
                return input_page(inputs[key],key,generation,arguments.get('offset',0),arguments.get('limit',paging.INPUT_CHARS))
        if operation in ('q09','navigate','evidence','search','inputs','input'):return self.generation_read(operation,arguments,role)
        if operation=='closeout':
            common.schema(arguments,*contract.CORRIDOR['closeout']);return self.closeout()
        if operation=='reready':
            common.schema(arguments,*contract.CORRIDOR['reready'])
            contract.value(isinstance(arguments['response'],str) and bool(arguments['response'].strip())
                    and len(arguments['response'].encode())<=65536,'response',
                    {'type':'nonempty string','maximum_utf8_bytes':65536})
            require(self.ensure_handoff() is not None,'CORRIDOR_NOT_PUBLISHED')
            state=self.status(role);head=state['handoff']['coverage']['pass_head']
            contract.value(state['handoff']['status']=='CHANGES_REQUESTED','response',
                {'required_status':'CHANGES_REQUESTED','source':'status.handoff.status'},
                'REVIEW_NOT_AWAITING_REPAIR')
            folder=self.root/'handoff/.agents/runs'/self.config['run_id']
            with tempfile.NamedTemporaryFile(prefix='response-',suffix='.md',dir=folder) as source:
                source.write(arguments['response'].encode());source.flush()
                return self.verdicts(role).command('reready','--head',head,'--response',source.name)
        if operation=='preview':
            common.schema(arguments,*contract.RENAME['preview'])
            require(isinstance(arguments['operations'],list) and all(isinstance(o,dict) for o in arguments['operations']),'REQUEST_SCHEMA')
            require(mixed.document_operations(arguments['operations']) is not None,'CORRIDOR_WRAPPER_REQUIRED')
        if operation=='publish':
            common.schema(arguments,*contract.BASE['publish'])
            try:answer=self.editor.publish(arguments['cid'])
            except ValueError as exc:
                if str(exc)!='PUBLICATION_CHAIN_LIMIT':raise
                # Same validated candidate, no revalidation, resource window only.
                self.editor.start_chain(self.editor.state['current'])
                answer=self.editor.publish(arguments['cid'])
            self.ensure_handoff()
            return answer
        allowed={'validation_evidence','candidate_status','navigate','inspect','query','q09','documents','document','preview','preview_page','confirm','validate','start_chain'}
        require(operation in allowed,'UNKNOWN_OPERATION')
        return self.editor.dispatch(operation,arguments,role)
