"""Bind the readiness obligation map to the text actually delivered.

This is an explicit, reviewable interpretation of the playbook, not an NLP
claim that arbitrary new instructions have automatically been understood.
The approved text hashes must match before a retained readiness report counts.
"""
import hashlib
import re

from structured_readiness_contract import require


RULES=(
    ('source','high-value-pass-contract','semantic names for the main routines',
     ('declare','rename','replace_expression','localize'),('source-inputs','edits'),
     'review of every published edge, including source changes'),
    ('ram','raw-ram-queue','Record both positive and',
     ('raw_ram_judgments',),('inventory-inputs','edits'),
     'published investigation-inventory-targets plus artifact_change review rows'),
    ('documents','canonical-artifacts','TERMINOLOGY_CROSSWALK.md',
     ('document_write',),('documents','edits'),
     'current document pages and authored-document changes on published edges'),
    ('ledger','pass-closeout','renames',
     ('ledger_append',),('ledger','edits'),
     'authored_ledger records for every published edge'),
    ('analogue','prior-project-reuse-gate','Treat analogue vocabulary as candidate semantics',
     ('scorecard_update',),('source-inputs','documents','edits'),
     'authored analogue decision and locally revalidated evidence'),
    ('deferrals','reviewer-simulation-checklist','Fix or explicitly defer',
     ('closeout',),('documents','edits'),
     'typed deferral rows in published review and documents.deferrals'),
    ('closeout','pass-closeout','REWORK_ITEMS',
     ('scorecard_update','closeout'),('documents','edits','closeout'),
     'scorecard protected-field checks and typed closeout review records'),
)


def sha(text):return hashlib.sha256(text.encode()).hexdigest()


def field_sources(reference, name, prefix='', seen=(), fields=None):
    """Expand nested operation objects; row keys and hashes must be visible too."""
    if name in seen:return {prefix.rstrip('.'): {'recursive_type':name,
        'source':'Each nested operand follows the same field contract shown above.'}}
    result={};shape=reference['types'][name]
    if fields is None:
        fields=(shape['required']+shape.get('optional',[]) if 'required' in shape else
                [field for field,spec in shape.items() if isinstance(spec,dict)
                 and field not in ('required','optional','one_of','values')])
    for field in fields:
        spec=shape.get(field,shape.get('values',{}))
        require(isinstance(spec,dict) and spec,'READINESS_UNCLASSIFIED_FIELD',field=prefix+field)
        path=prefix+field
        if any(key in spec for key in ('source','authored','enum','enum_items')):
            result[path]=spec
        kind=spec.get('type','')
        array='array of ' in kind
        nested=kind.split('array of ',1)[-1].split()[0] if array else kind
        if nested in reference['types']:
            result.update(field_sources(reference,nested,path+('[]' if array else '')+'.',(*seen,name)))
        elif 'allowed' in spec:result[path]=spec
    return result


def section(text, anchor):
    marker='<a id="'+anchor+'"></a>'
    start=text.find(marker)
    require(start>=0,'READINESS_OBLIGATION_TEXT_MISSING',anchor=anchor)
    end=text.find('<a id="',start+len(marker))
    return text[start:end if end>=0 else len(text)]


def bind(task, guidance, reference):
    require('Obtain identities from your own results' in task and
            '409600' in task and '24576' in task and 'eight logical requests' in task,
            'READINESS_TASK_POLICY_CHANGED')
    exception=next((p for p in task.split('\n\n') if
                   'Playbook-required cleanup outside the frozen edit envelope' in p),None)
    require(exception is not None and 'one kind=static row per family' in exception,
            'READINESS_OBLIGATION_TEXT_MISSING',anchor='envelope-exception')
    rows=[]
    for ident,anchor,required,operations,costs,review in RULES:
        text=section(guidance,anchor)
        require(required in text,'READINESS_OBLIGATION_TEXT_MISSING',anchor=anchor)
        if ident=='ram':
            require('negative results immediately' in text,'READINESS_OBLIGATION_TEXT_MISSING',anchor=anchor)
        inputs={}
        for operation in operations:
            shape=reference['operations'][operation]
            fields=list(dict.fromkeys(shape['required']+shape.get('optional',[])+
                [key for condition in shape.get('when',[]) for key in condition.get('required',[])]))
            inputs[operation]=field_sources(reference,shape['fields'],
                fields=[key for key in fields if key!='kind'])
        rows.append({'id':ident,'anchor':anchor,'delivered_rule':text,'rule_sha256':sha(text),
            'operations':list(operations),'field_contracts':inputs,
            'cost_groups':list(costs),'reviewer_read_path':review})
    return {'schema':'editor-readiness-obligations-v1','task_sha256':sha(task),
        'guidance_sha256':sha(guidance),'envelope_exception_sha256':sha(exception),'rows':rows,
        'coverage_requirements':{'source':'every frozen edit target',
            'ram':'every corridor byte, including deferred or negative judgments'},
        'limits':{'logical_requests_per_question':8,'question_response_bytes':409600,
                  'next_response_bytes':24576},
        'interpretation':'Review this map against the bound task and selected guidance. '
            'A changed text hash invalidates prior readiness; semantic decisions are not certified by this rehearsal.'}


def verify_text(record, task, guidance):
    require(record['task_sha256']==sha(task) and record['guidance_sha256']==sha(guidance),
            'READINESS_OBLIGATION_TEXT_CHANGED')


def table(record, reports):
    lines=['| Obligation | Operations | Source of inputs | Measured cost groups | Reviewer read path |',
           '| --- | --- | --- | --- | --- |']
    for row in record['rows']:
        fields=[]
        for operation,specs in row['field_contracts'].items():
            for field,spec in specs.items():
                if isinstance(spec,dict):
                    meaning=spec.get('source',spec.get('authored',spec.get('values',spec.get('enum',spec.get('allowed')))))
                    fields.append(operation+'.'+field+': '+str(meaning))
        costs=[]
        for role,report in reports.items():
            questions=report['budget']['questions']
            for name in row['cost_groups']:
                if name in questions:
                    q=questions[name]
                    costs.append(f"{role}/{name}: {q['logical_requests']}/8 requests, {q['bytes']}/409600 response bytes")
        lines.append('| '+ ' | '.join((row['anchor'],', '.join(row['operations']),
            '; '.join(fields).replace('|','/'),'; '.join(costs),row['reviewer_read_path']))+' |')
    lines.append('\nShared cost groups appear in several rows; charge each group only once.')
    for role,report in reports.items():
        b=report['budget']
        lines.append(f"\n{role}: {b['investigation_bytes']}/{b['allowance_bytes']} investigation bytes; "
                     f"{b['lifecycle_estimated_tokens']}/{b['lifecycle_token_reserve']} lifecycle tokens at "
                     f"{b['lifecycle_bytes_per_1000_tokens']}/1000 bytes per token. "
                     f"{b['next_response_reserved_bytes']} response bytes reserved before every call.")
    return '\n'.join(lines)+'\n'
