"""Hybrid role contracts without context admission or investigation receipts."""
import json
import os
from . import hybrid_facts as facts, hybrid_service, operation_contract as contract

EXTRA = {
    'contract': ((), ('section',)),
    'fact': (('generation', 'query'), ('offset', 'limit')),
    'document_slice': (('generation', 'path', 'start', 'end'), ()),
    'ram_rows': (('generation', 'addresses'), ()),
    'fact_detail': (('fact_id',), ('offset','limit')),
    'job': (('generation','name'), ()),
    'job_result': (('job_id',), ('artifact','offset','limit')),
    'guidance': contract.CORRIDOR['guidance'],
}


def offered(role):
    return [name for name in contract.offered(role, 'corridor') if name not in ('inputs', 'input')] + list(EXTRA)


def specification(section=None):
    from . import edit_contract
    if section == 'reads':
        from . import search, navigation, rename_service
        return {'arguments':{name:contract.complete_entry(name,'implementer','corridor')
                             for name in ('query','navigate','inspect','q09','search','documents','document','evidence')},
                'evidence_views':{view:contract.keys(shape) for view,shape in rename_service.EVIDENCE_ARGUMENTS.items()},
                'search':{'help':search.TOOL_HELP,'queries':{name:contract.keys(shape) for name,shape in search.QUERY_SCHEMAS.items()}},
                'navigation':{'views':list(navigation.VIEWS),'spans':list(navigation.SPANS),
                    'selection':'symbols/comments take optional contains; other views take exactly one symbol or returned record_id'}}
    if section == 'fields':
        types = {name:spec for owner in edit_contract.owners() for name,spec in owner.REFERENCE_TYPES.items()}
        types['raw_ram_judgments_fields'] = {**types['raw_ram_judgments_fields'],
            'preimage':{'source':'ram_rows.preimage or evidence(artifact_rows).preimage'}}
        types['raw_ram_change'] = {**types['raw_ram_change'],
            'key':{'source':'ram_rows.records[].key or evidence(artifact_rows).records[].key'},
            'preimage':{'source':'same selected row_preimage'}}
        types['document_fields'] = {**types['document_fields'],
            'preimage':{'source':'document.preimage or document_slice.preimage; null only for a new document'},
            'text':{'authored':'UTF-8 Markdown: complete file for document_write, replacement range for document_patch; at most 262144 bytes, no NUL'}}
        types['hybrid_submission_fields'] = {
            'citations':{'source':'array of fact.fact_id values from current-generation queries'},
            'claims':{'type':'array of data_format_claim'},
            'data_format_claim':{'required':['kind','subject','fact_id'],'optional':[],
                'kind':{'enum':['data_format']},'subject':{'source':'fact.query.subject for family=data'},
                'fact_id':{'source':'that fact.fact_id; also included in citations'}}}
        return {'types':types}
    facts.refuse(section is None, 'REQUEST_SCHEMA', 'section', 'omit for operations; fields or reads for detailed rules')
    return {'schema':'hybrid-interface-v1',
            'rules':[
                'Structured reads are primary; raw reads remain available. Re-query after compaction.',
                'No context-coverage accounting, read quotas or admission pricing.',
                'Semantic writes carry citations: arrays of current fact.fact_id values.',
                'A fact ID binds the complete service-side set, independent of which pages you read.',
                'RAM facts retain unresolved accesses; those alone do not prevent a name or judgment.',
                'Citations prove subject and scope, not the truth of an authored name or interpretation.',
                'Document writes/patches cite facts. Every data-format claim also carries claims[].',
                'claims[] has kind=data_format, subject from the data fact query, and its fact_id.',
                'Missing/stale/wrong-subject facts refuse unchanged; re-query or correct the subject.',
                'FACT_STORE_CHANGED stops on changed stored facts or preview bindings; do not retry it.',
                'Call contract(section=fields) for the authored/source fields and nested operation rules.',
                'Call contract(section=reads) for structured read selectors, views and search predicates.',
                'job names are project-inventory, project-next-pass, project-verify, project-process-check, project-docs-check.',
                'Jobs run fixed wrappers in service scratch. Their output is advisory, never a new generation or citation.',
                'Review shows complete-set summaries; use fact_detail(fact_id) for retained historical rows on demand.',
                'Use the independent reviewer for semantic truth and the whole published diff.',
            ],
            'fact_queries':{'family':['references','record','expression','ram','data'],
                            'subject':'RAM address integer, otherwise a current native record ID'},
            'citation_requirements':{
                'rename':'references(declaration_id); RAM(value) for address-valued equates',
                'localize':'references(declaration_id) and record(scope_id)',
                'declare':'record(anchor_id); RAM(value) for every address-valued equate; computed values are checked by native certification',
                'replace_expression':'expression(expression_id); RAM(native memory address) if applicable',
                'raw_ram_judgments':'RAM(key) for every changed row, including deferrals',
                'reflow_data':'data facts covering every record_id',
                'extent_rows/blob_rows':'data facts covering each non-deleted row label, including labels created or renamed in this batch',
                'comment_insert':'record(anchor_id)',
                'document_write/document_patch/comment_replace/unit_replace':'current supporting facts'},
            'document_patch':{'required':['kind','path','preimage','reason','start','end','range_preimage','text','citations'],
                              'range':'zero-based, end-exclusive lines from document_slice; preserves other bytes'},
            'operations':{kind:{**shape, 'optional':[*shape['optional'],'citations','claims'],
                               'common_fields':'hybrid_submission_fields'}
                          for owner in edit_contract.owners() for kind,shape in owner.OPERATION_SCHEMAS.items()},
            'role_operations':{role:offered(role) for role in ('implementer','reviewer')}}


def request(operation, arguments, role):
    facts.refuse(role in ('implementer','reviewer'), 'REQUEST_SCHEMA', 'role', 'operator-fixed role')
    facts.refuse(operation in offered(role), 'UNKNOWN_OPERATION', 'operation', offered(role))
    if operation in EXTRA:
        contract.check(arguments, EXTRA[operation])
        if 'generation' in arguments:
            facts.refuse(isinstance(arguments['generation'], str), 'REQUEST_SCHEMA', 'generation', 'status.generation')
    elif operation == 'preview':
        contract.check(arguments, contract.RENAME['preview'])
        facts.refuse(isinstance(arguments['operations'], list), 'REQUEST_SCHEMA', 'operations', 'array')
        facts.refuse(isinstance(arguments['generation'], str), 'REQUEST_SCHEMA', 'generation', 'status.generation')
    else:
        contract.request_arguments(operation, arguments, role, 'corridor')


def listing(role):
    return {'tools':[{'name':'operation', 'description':
        'Structured facts and typed writes. Call contract for citation and edit rules. '
        'Reads have no context accounting or quotas; re-query freely after compaction.',
        'inputSchema':{'type':'object','properties':{
            'operation':{'type':'string','enum':offered(role)},
            'arguments':{'type':'object','description':'Per-operation fields: '+json.dumps({
                name:contract.keys(EXTRA.get(name, contract.corridor().get(name))) for name in offered(role)},separators=(',',':'))},
        },'required':['operation','arguments'],'additionalProperties':False}}]}


def stable_view(controller):
    """One operator-owned path; sandbox qualification must allow its resolved target read-only."""
    with controller.editor.transaction(write=True):
        state = controller.editor.state
        target = state['generations'][state['current']]['checkout']
        view = controller.root/'view'
        if view.is_symlink() and os.readlink(view) == target:
            return str(view)
        if view.exists() or view.is_symlink():
            facts.refuse(view.is_symlink(), 'FACT_STORE_CHANGED', 'view', 'service-owned symlink')
        temporary = controller.root/'view.new'
        temporary.unlink(missing_ok=True)
        temporary.symlink_to(target, target_is_directory=True)
        temporary.replace(view)
        return str(view)


def dispatch(controller, operation, arguments, role):
    request(operation, arguments, role)
    if operation == 'contract':
        return specification(**arguments)
    if operation == 'fact':
        return facts.issue(controller.editor, **arguments)
    if operation == 'fact_detail':
        return facts.detail(controller.editor, **arguments)
    if operation in ('job','job_result'):
        from . import hybrid_jobs
        return (hybrid_jobs.run if operation=='job' else hybrid_jobs.read)(controller.editor, **arguments)
    if operation == 'document_slice':
        return hybrid_service.document_slice(controller.editor, **arguments)
    if operation == 'ram_rows':
        return hybrid_service.ram_rows(controller.editor, **arguments)
    if operation == 'guidance':
        return {**controller.guidance(arguments), 'applicability':
            'For hybrid-v1, read quotas, coverage-in-context, mandatory investigation handoffs, '
            'bulk startup and admission pricing are retired. Other semantic, parity, review and '
            'closeout rules in this historical guidance still apply.'}
    result = controller._dispatch(operation, arguments, role)
    if operation in ('status', 'publish'):
        result = {**result, 'read_path':stable_view(controller), 'interface':'hybrid-v1'}
    return result
