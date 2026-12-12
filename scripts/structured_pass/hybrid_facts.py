"""Service-issued complete native fact sets; no model read receipts or quotas."""
from collections import Counter
from fnmatch import fnmatchcase
import json

from . import evidence_views as views, operation_contract as contract
from . import service
from .model import digest


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()


def refuse(condition, code, field, expected):
    if not condition:
        raise contract.RequestError(code, field=field, expected=expected)


def build(model, generation, query):
    contract.check(query, (('family', 'subject'), ()))
    family, subject = query['family'], query['subject']
    refuse(family in ('references', 'record', 'expression', 'ram', 'data'),
           'FACT_QUERY_INVALID', 'family', ['references', 'record', 'expression', 'ram', 'data'])
    if family == 'ram':
        refuse(type(subject) is int and 0 <= subject <= 65535,
               'FACT_QUERY_INVALID', 'subject', 'CPU address in 0..65535')
        rows = views.memory(model, address=subject)
        scope = 'All native memory effects, with possible indexed and unresolved indirect accesses separate.'
    else:
        refuse(isinstance(subject, str) and subject in model.nodes,
               'FACT_QUERY_INVALID', 'subject', 'current navigate record or expression ID')
        node = model.node(subject)
        if family == 'references':
            refuse(node in model.declaration_records, 'FACT_QUERY_INVALID', 'subject', 'declaration ID')
            rows = [{**views.identity(model, ref), 'declaration_id':subject,
                     'statement':model.statement(model.context(ref)),
                     'effects':model.instructions.get(model.context(ref))}
                    for ref, declaration in sorted(model.bindings.items()) if declaration == node]
            scope = 'All native bound references. Raw, indirect and fall-through transfers are not inferred.'
        elif family == 'record':
            rows = [model.statement(node)]
            scope = 'One native statement/declaration and its expressions, not a procedure-boundary claim.'
        elif family == 'expression':
            rows = views.expression(model, subject)
            scope = 'The selected native expression and all its expression descendants.'
        else:
            rows = views.data_rows(model, subject)
            scope = 'Native data operands through the selected data extent; interpretation remains reviewed.'
    categories = Counter(row.get('category', family) for row in rows)
    body = {'schema':'hybrid-fact-v1', 'generation':generation,
            'source_sha256':digest(model.source),
            'model_id':model.document['identity']['model_id'],
            'query':query, 'scope':scope, 'complete':True,
            'set_sha256':digest(canonical(rows)), 'count':len(rows),
            'categories':dict(sorted(categories.items())),
            'unresolved_count':categories.get('unresolved_indirect_destination', 0),
            'rows':rows}
    return {'fact_id':digest(canonical(body)), **body}


def summary(fact):
    return {key:value for key,value in fact.items() if key != 'rows'}


def issue(editor, generation, query, offset=0, limit=12):
    with editor.transaction(write=True):
        refuse(generation == editor.state['current'], 'FACT_STALE', 'generation', 'status.generation')
        fact = build(editor.model(generation), generation, query)
        page = views.page(fact['rows'], offset, limit)
        directory = editor.root/'facts'
        directory.mkdir(exist_ok=True)
        path = directory/(fact['fact_id']+'.json')
        raw = canonical(fact)
        if path.exists():
            if path.read_bytes() != raw:
                raise ValueError('FACT_STORE_CHANGED')
        else:
            path.write_bytes(raw)
        return {**summary(fact), **page}


def load(editor, model, generation, fact_id):
    refuse(isinstance(fact_id, str) and len(fact_id) == 64 and
           all(c in '0123456789abcdef' for c in fact_id),
           'FACT_MISSING', 'citations[]', 'fact.fact_id returned by this service')
    path = editor.root/'facts'/(fact_id+'.json')
    refuse(path.is_file(), 'FACT_MISSING', 'citations[]', 'issue a fact query first')
    fact = json.loads(path.read_bytes())
    body = {key:value for key,value in fact.items() if key != 'fact_id'}
    if fact.get('fact_id') != fact_id or digest(canonical(body)) != fact_id:
        raise ValueError('FACT_STORE_CHANGED')
    refuse(fact['generation'] == generation, 'FACT_STALE', 'citations[]', 're-query the current generation')
    refuse(fact['complete'] is True, 'FACT_INCOMPLETE', 'citations[]', 'a complete service-side fact set')
    if build(model, generation, fact['query']) != fact:
        raise ValueError('FACT_STORE_CHANGED')
    return fact


def detail(editor, fact_id, offset=0, limit=12):
    """Read a retained fact without requiring its base to remain current."""
    refuse(isinstance(fact_id,str) and len(fact_id)==64 and all(c in '0123456789abcdef' for c in fact_id),
           'FACT_MISSING','fact_id','issued fact_id from this pass or published review')
    with editor.transaction():
        path=editor.root/'facts'/(fact_id+'.json')
        refuse(path.is_file(),'FACT_MISSING','fact_id','issued fact_id from this pass')
        stored=json.loads(path.read_bytes())
        generation=stored['generation']
        fact=load(editor,editor.model(generation),generation,fact_id)
        return {**summary(fact),**views.page(fact['rows'],offset,limit)}


def check(editor, generation, operations, citations):
    """Check submitted operation subjects, never the model's retained context."""
    from . import artifact_edits, edit_contract
    model = editor.model(generation)
    refuse(len(operations) == len(citations), 'FACT_MISSING', 'operations', 'one citation list per operation')
    # Artifact labels may name declarations created or renamed in this batch.
    # Resolve them to their native pre-edit subject, never parse authored source.
    subjects = dict(model.declarations)
    for op in operations:
        if op['kind'] == 'rename':subjects[op['new_name']] = model.node(op['declaration_id'])
        elif op['kind'] == 'declare' and op['declaration_kind'] == 'label':
            subjects[op['name']] = model.node(op['anchor_id'])
        elif op['kind'] == 'reflow_data':
            for boundary in op.get('boundaries', []):
                subjects[boundary['name']] = model.context(model.node(boundary['operand_id']))
    bound = []; loaded = {}
    for index, (op, ids) in enumerate(zip(operations, citations)):
        refuse(isinstance(ids, list) and all(isinstance(i, str) for i in ids),
               'FACT_MISSING', f'operations[{index}].citations', 'array of issued fact IDs')
        facts = []
        for ident in dict.fromkeys(ids):
            if ident not in loaded:loaded[ident] = load(editor, model, generation, ident)
            facts.append(loaded[ident])
        def need(family, subject):
            refuse(any(f['query'] == {'family':family, 'subject':subject} for f in facts),
                   'FACT_SUBJECT_MISMATCH', f'operations[{index}].citations',
                   {'family':family, 'subject':subject, 'generation':generation})
        kind = op['kind']
        if kind in ('rename', 'localize', 'delete_declaration'):
            need('references', op['declaration_id'])
            if kind == 'localize':
                need('record', op['scope_id'])
            node = model.node(op['declaration_id'])
            if model.declaration_records[node]['kind'] == 'equ':
                value = model.values.get(model.name(node))
                if type(value) is int and 0 <= value <= 65535:
                    need('ram', value)
        elif kind == 'declare':
            need('record', op['anchor_id'])
            # Every address-valued declaration gets the whole access set, even
            # if it is ultimately used as a numeric rather than a RAM constant.
            expression = op.get('expression', {})
            if 'integer' in expression and type(expression['integer']) is int and 0 <= expression['integer'] <= 65535:
                need('ram', expression['integer'])
        elif kind == 'replace_expression':
            need('expression', op['expression_id'])
            node = model.context(model.node(op['expression_id']))
            access = model.instructions.get(node, {}).get('memory_access') or {}
            address = (access.get('data') or {}).get('address')
            if type(address) is int:
                need('ram', address)
        elif kind == 'raw_ram_judgments':
            refuse(isinstance(op['changes'], list) and all(isinstance(c, dict) for c in op['changes']),
                   'REQUEST_SCHEMA', 'changes', 'array of typed inventory changes')
            for change in op['changes']:
                edit_contract.check(change, artifact_edits.JUDGMENT_CHANGE, 'ARTIFACT_EDIT_SCHEMA')
                try: address = int(change['key'], 16)
                except (ValueError, TypeError):
                    raise contract.RequestError('FACT_QUERY_INVALID', field='changes[].key',
                                                expected='artifact_rows key') from None
                need('ram', address)
        elif kind == 'reflow_data':
            covered = {row['statement_id'] for f in facts if f['query']['family'] == 'data' for row in f['rows']}
            refuse(set(op['record_ids']) <= covered, 'FACT_SUBJECT_MISMATCH',
                   f'operations[{index}].citations', {'data_records':op['record_ids']})
        elif kind in ('extent_rows', 'blob_rows'):
            covered = {row['statement_id'] for f in facts if f['query']['family'] == 'data' for row in f['rows']}
            for change in op['changes']:
                edit_contract.check(change, artifact_edits.ROW_CHANGE, 'ARTIFACT_EDIT_SCHEMA')
                row = change['row']
                if row is None:continue # Removing a claim is governed by its row preimage.
                refuse(isinstance(row, dict) and isinstance(row.get('label'), str),
                       'ARTIFACT_EDIT_SCHEMA', 'changes[].row.label', 'native data label')
                selected = {node for name,node in subjects.items()
                            if name == row['label'] or kind == 'blob_rows' and fnmatchcase(name,row['label'])}
                refuse(bool(selected), 'FACT_SUBJECT_MISMATCH', f'operations[{index}].citations',
                       {'data_label':row['label'], 'rule':'current data label or a label introduced in this batch'})
                expected = {r['statement_id'] for node in selected for r in views.data_rows(model, model.ids[node])}
                refuse(expected <= covered, 'FACT_SUBJECT_MISMATCH', f'operations[{index}].citations',
                       {'data_label':row['label'], 'data_records':sorted(expected)})
        elif kind == 'comment_insert':
            need('record', op['anchor_id'])
        elif kind in ('document_write', 'document_patch', 'comment_replace', 'unit_replace'):
            refuse(bool(facts), 'FACT_MISSING', f'operations[{index}].citations',
                   'current structured facts for the authored semantic prose')
        bound.extend({'operation_index':index, 'fact_id':fact['fact_id']} for fact in facts)
    return bound


ERRORS = frozenset(('FACT_QUERY_INVALID', 'FACT_MISSING', 'FACT_STALE',
                    'FACT_INCOMPLETE', 'FACT_SUBJECT_MISMATCH', 'FACT_STORE_CHANGED'))
service.PUBLIC_ERROR_CODES |= ERRORS
