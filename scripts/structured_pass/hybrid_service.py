"""Opt-in fact-cited writes over the existing publication and review lifecycle."""
import json

from . import authored_documents, hybrid_facts as facts
from . import service as common
from . import operation_contract as contract


def service_class(base):
    class HybridService(base):
        @common.state_operation(write=True)
        def preview(self, generation, operations, cid=None, role='implementer'):
            if role != 'implementer':
                raise ValueError('REVIEWER_MUTATION_DENIED')
            facts.refuse(generation == self.state['current'], 'FACT_STALE', 'generation', 'status.generation')
            facts.refuse(isinstance(operations, list) and all(isinstance(op, dict) for op in operations),
                         'REQUEST_SCHEMA', 'operations', 'array of typed operations')
            clean, citations, claims = [], [], []
            for index, original in enumerate(operations):
                op = dict(original)
                citations.append(op.pop('citations', []))
                facts.refuse(isinstance(citations[-1], list) and all(isinstance(v, str) for v in citations[-1]),
                             'FACT_MISSING', f'operations[{index}].citations', 'array of issued fact IDs')
                item_claims = op.pop('claims', [])
                facts.refuse(isinstance(item_claims, list), 'REQUEST_SCHEMA', 'claims', 'array of structured claims')
                for claim in item_claims:
                    contract.check(claim, (('kind', 'subject', 'fact_id'), ()))
                    facts.refuse(claim['kind'] == 'data_format', 'REQUEST_SCHEMA', 'claims[].kind', 'data_format')
                    bound = facts.load(self, self.model(generation), generation, claim['fact_id'])
                    facts.refuse(bound['query'] == {'family':'data', 'subject':claim['subject']},
                                 'FACT_SUBJECT_MISMATCH', 'claims[].fact_id',
                                 {'family':'data', 'subject':claim['subject']})
                    facts.refuse(claim['fact_id'] in citations[-1], 'FACT_MISSING', 'citations', 'include the claim fact ID')
                    claims.append({'operation_index':index, **claim})
                clean.append(op)
            contract.request_arguments('preview', {'generation':generation,'operations':clean,
                **({'cid':cid} if cid is not None else {})}, role, 'corridor')
            self.plan(self.model(generation), clean)
            bound = facts.check(self, generation, clean, citations)
            result = super().preview(generation, clean, cid, role)
            native = result['preview_digest']
            record = {'native_preview':native, 'generation':generation,
                      'operations':clean, 'citations':citations, 'claims':claims,
                      'bound':bound}
            token = common.digest(facts.canonical(record))
            self.state.setdefault('hybrid_previews', {})[token] = record
            self.save()
            return {**result, 'preview_digest':token, 'fact_bindings':len(bound),
                    'claims':claims, 'citation_review':'Publication retains complete fact sets; review summaries link to fact_detail.'}

        def checked_preview(self, generation, token):
            record = self.state.get('hybrid_previews', {}).get(token)
            facts.refuse(record is not None, 'PREVIEW_REQUIRED', 'preview_digest', 'hybrid preview.preview_digest')
            if common.digest(facts.canonical(record)) != token:
                raise ValueError('FACT_STORE_CHANGED')
            facts.refuse(record['generation'] == generation == self.state['current'],
                         'FACT_STALE', 'generation', 'status.generation')
            if facts.check(self, generation, record['operations'], record['citations']) != record['bound']:
                raise ValueError('FACT_STORE_CHANGED')
            return record

        @common.state_operation()
        def preview_page(self, generation, preview_digest, offset=0, limit=12):
            record = self.checked_preview(generation, preview_digest)
            result = super().preview_page(generation, record['native_preview'], offset, limit)
            return {**result, 'preview_digest':preview_digest}

        @common.state_operation(write=True)
        def confirm(self, generation, preview_digest, role='implementer'):
            if role != 'implementer':
                raise ValueError('REVIEWER_MUTATION_DENIED')
            record = self.checked_preview(generation, preview_digest)
            result = super().confirm(generation, record['native_preview'], role)
            self.state.setdefault('hybrid_candidates', {})[result['candidate']] = record
            del self.state['hybrid_previews'][preview_digest]
            self.save()
            return {**result, 'confirmed_preview_digest':preview_digest}

        def candidate_facts(self, cid):
            candidate = self.candidate(cid)
            record = self.state.get('hybrid_candidates', {}).get(cid)
            if record is None or record['operations'] != candidate['operations'] or record['generation'] != candidate['base']:
                raise ValueError('FACT_STORE_CHANGED')
            if facts.check(self, candidate['base'], candidate['operations'], record['citations']) != record['bound']:
                raise ValueError('FACT_STORE_CHANGED')
            return record

        def validate(self, cid, role='implementer'):
            # The normal validator owns the long-lived write lock. Its plan and
            # provenance callbacks recheck the persisted citation binding there.
            with self.transaction():
                self.candidate_facts(cid)
            return super().validate(cid, role)

        def after_certification(self, checkout, changed, operations):
            # Only xasm evaluates authored expressions. A computed EQU cannot
            # evade its RAM subject by spelling the same value as arithmetic.
            cid = next(cid for cid, c in self.state['candidates'].items()
                       if c['status'] == 'validating' and c['operations'] == operations)
            record = self.candidate_facts(cid)
            before = self.model(record['generation'])
            for index, op in enumerate(operations):
                if op['kind'] != 'declare' or op['declaration_kind'] != 'equ':
                    continue
                value = changed.values.get(op['name'])
                if type(value) is int and 0 <= value <= 65535:
                    cited = [facts.load(self, before, record['generation'], ident)
                             for ident in record['citations'][index]]
                    facts.refuse(any(f['query'] == {'family':'ram','subject':value} for f in cited),
                                 'FACT_SUBJECT_MISMATCH', f'operations[{index}].citations',
                                 {'family':'ram','subject':value,'source':'native evaluated declaration'})
            return super().after_certification(checkout, changed, operations)

        def provenance(self, before, after, operations):
            candidates = [cid for cid, c in self.state['candidates'].items()
                          if c['status'] == 'validating' and c['operations'] == operations]
            if len(candidates) != 1:
                raise ValueError('FACT_STORE_CHANGED')
            record = self.candidate_facts(candidates[0])
            return [*super().provenance(before, after, operations),
                    {'kind':'structured_facts', 'base_generation':record['generation'],
                     'claims':record['claims'], 'bindings':record['bound'],
                     'facts':[facts.load(self, before, record['generation'], ident)
                              for ident in dict.fromkeys(row['fact_id'] for row in record['bound'])]}]

    return HybridService


def document_slice(editor, generation, path, start, end):
    with editor.transaction():
        editor.model(generation)
        record = editor.state['generations'][generation]
        authored_documents.path_allowed(path, editor.project, editor.source, editor.ownership)
        data = authored_documents.read(record['checkout'], record['manifest'], path)
        facts.refuse(data is not None, 'DOCUMENT_NOT_FOUND', 'path', 'existing authored document')
        lines = data.decode().splitlines(keepends=True)
        facts.refuse(type(start) is int and type(end) is int and 0 <= start <= end <= len(lines),
                     'DOCUMENT_SCHEMA', 'start/end', 'zero-based, end-exclusive line range')
        text = ''.join(lines[start:end])
        return {'generation':generation, 'path':path, 'preimage':common.digest(data),
                'start':start, 'end':end, 'total_lines':len(lines), 'text':text,
                'range_preimage':common.digest(text.encode())}


def ram_rows(editor, generation, addresses):
    """Reuse the inventory-key projection without an investigation handoff."""
    from . import artifact_edits
    facts.refuse(isinstance(addresses, list) and 1 <= len(addresses) <= 64 and
                 all(type(a) is int and 0 <= a <= 65535 for a in addresses),
                 'REQUEST_SCHEMA', 'addresses', '1..64 CPU addresses')
    facts.refuse(len(set(addresses)) == len(addresses), 'REQUEST_SCHEMA', 'addresses', 'unique CPU addresses')
    with editor.transaction():
        editor.model(generation)
        record = editor.state['generations'][generation]
        path = editor.project + artifact_edits.RAW_RAM_PATH
        data = authored_documents.read(record['checkout'], record['manifest'], path)
        facts.refuse(data is not None, 'DOCUMENT_NOT_FOUND', 'addresses', 'existing RAM inventory')
        rows = {r['addr_hex']:r for r in artifact_edits.raw_ram_rows(data)}
        result = []
        for address in addresses:
            key = f'0x{address:04x}'
            facts.refuse(key in rows, 'ARTIFACT_ROW_INVALID', 'addresses[]',
                         {'address':address,'rule':'address must exist in the current RAM inventory'})
            row = rows[key]
            result.append({'address':address,'key':key,'row_preimage':artifact_edits.row_hash(row),
                           **{k:row[k] for k in ('status','proposed_symbol','notes')}})
        return {'generation':generation,'path':path,'preimage':common.digest(data),'records':result}
