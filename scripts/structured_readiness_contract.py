"""Check rehearsal requests against the contract and responses delivered to a role.

The driver supplies authored prose and response references. It cannot substitute
an internal model ID for a response reference, even if it happens to be correct.
This module has no filesystem or service-model access.
"""
import copy
from dataclasses import dataclass
import hashlib
import json
import re


class Refusal(ValueError):
    def __init__(self, code, **details):
        super().__init__(code)
        self.code, self.details = code, details


def require(condition, code, **details):
    if not condition:
        raise Refusal(code, **details)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


@dataclass(frozen=True)
class Source:
    response: int
    path: tuple


def encode_request(value):
    if isinstance(value,Source):return ['source',value.response,list(value.path)]
    if isinstance(value,dict):return ['object',{k:encode_request(v) for k,v in value.items()}]
    if isinstance(value,list):return ['array',[encode_request(v) for v in value]]
    return ['literal',value]


def decode_request(value):
    require(isinstance(value,list) and len(value)>=2,'READINESS_REQUEST_RECORD_CHANGED')
    if value[0]=='source' and len(value)==3:return Source(value[1],tuple(value[2]))
    require(len(value)==2,'READINESS_REQUEST_RECORD_CHANGED')
    if value[0]=='object':return {k:decode_request(v) for k,v in value[1].items()}
    if value[0]=='array':return [decode_request(v) for v in value[1]]
    require(value[0]=='literal','READINESS_REQUEST_RECORD_CHANGED')
    return value[1]


class Contract:
    def __init__(self, listing, role):
        self.role = role
        self.responses = []
        self.digests = []
        self.origins = []
        self.reference = None
        tool = listing['tools'][0]
        description = tool['inputSchema']['properties']['arguments']['description']
        marker = '\nArgument contract (required and optional keys; no other keys accepted):\n'
        require(marker in description, 'READINESS_CONTRACT_MISSING')
        self.entries = json.loads(description.split(marker, 1)[1])
        self.record(listing, {'operation':'tools/list'})

    def record(self, response, origin):
        value = copy.deepcopy(response)
        self.responses.append(value)
        self.digests.append(hashlib.sha256(canonical(value)).hexdigest())
        self.origins.append(copy.deepcopy(origin))
        return len(self.responses)-1

    def value(self, source):
        require(isinstance(source, Source) and type(source.response) is int and
                0 <= source.response < len(self.responses), 'READINESS_SOURCE_NOT_DELIVERED')
        value = self.responses[source.response]
        require(hashlib.sha256(canonical(value)).hexdigest() == self.digests[source.response],
                'READINESS_RESPONSE_CHANGED')
        try:
            for part in source.path:
                value = value[part]
        except (KeyError, IndexError, TypeError):
            raise Refusal('READINESS_SOURCE_NOT_DELIVERED', response=source.response, path=source.path) from None
        return copy.deepcopy(value)

    def assemble_input(self, responses):
        """Only decode JSON whose complete, contiguous text was actually received."""
        require(bool(responses), 'READINESS_INPUT_INCOMPLETE')
        pages = [self.value(Source(i, ())) for i in responses]
        first = pages[0]; offset = 0; text = ''
        for index, page in enumerate(pages):
            require(all(page.get(k) == first.get(k) for k in ('id','generation','sha256','total_characters'))
                    and page.get('offset') == offset and isinstance(page.get('text'),str),
                    'READINESS_INPUT_INCOMPLETE')
            text += page['text']; offset += len(page['text'])
            require(page.get('next_offset') == (offset if index+1 < len(pages) else None),
                    'READINESS_INPUT_INCOMPLETE')
        require(offset == first['total_characters'] and
                hashlib.sha256(text.encode()).hexdigest() == first['sha256'], 'READINESS_INPUT_INCOMPLETE')
        value = json.loads(text)
        result = self.record(value, {'operation':'decoded-input','input_id':first['id'],
                                     'responses':list(responses)})
        if first['id'] == 'operation-reference':
            require(value.get('schema') == 'operation-reference-v1', 'READINESS_CONTRACT_MISSING')
            self.reference = copy.deepcopy(value)
            self.reference_raw_sha256=first['sha256']
            self.entries = value['arguments'][self.role]
        elif first['id']=='investigation-inventory-targets' and value.get('contract_updates'):
            updates=value['contract_updates']
            require(self.reference is not None and updates['base_sha256']==self.reference_raw_sha256,
                    'READINESS_CONTRACT_CHANGED')
            allowed={('types','raw_ram_change','key'),('types','raw_ram_judgments_fields','preimage'),
                     ('types','source_expression','declaration_id')}
            seen=set()
            for update in updates['fields']:
                path=tuple(update['path'])
                require(path in allowed and path not in seen,'READINESS_CONTRACT_CHANGED')
                seen.add(path)
                target=self.reference
                for part in path[:-1]:target=target[part]
                require(target[path[-1]]==update['before'],'READINESS_CONTRACT_CHANGED')
                target[path[-1]]=copy.deepcopy(update['after'])
        return result

    def request(self, operation, arguments):
        require(operation in self.entries, 'READINESS_OPERATION_NOT_OFFERED', operation=operation)
        entry = self.entries[operation]
        self.shape(arguments, entry, 'arguments')
        proofs = []
        resolved = {}
        self.batch_declarations=set()
        for op in arguments.get('operations',[]):
            if isinstance(op,dict) and op.get('kind')=='declare':
                name=op.get('name')
                if isinstance(name,Source):name=self.value(name)
                if isinstance(name,str):self.batch_declarations.add('new:'+name)
        for key, value in arguments.items():
            if key in entry.get('sources', {}):
                spec = {'source':entry['sources'][key]}
            else:
                spec = entry.get('values', {}).get(key, {})
            # Bootstrap uses only status, inputs and input. Missing value prose
            # grants no authored values; optional continuations must be sourced.
            if self.reference is None:
                require(operation in ('status','inputs','input'), 'READINESS_REFERENCE_REQUIRED')
                spec = spec or {'source':'earlier response'}
            resolved[key] = self.resolve(value, spec, 'arguments.'+key, proofs)
        return resolved, proofs

    @staticmethod
    def shape(value, spec, path):
        require(isinstance(value, dict), 'READINESS_ARGUMENT_SHAPE', field=path)
        required = list(spec.get('required', []))
        for condition in spec.get('when', []):
            if value.get(condition['field']) == condition['equals']:
                required += condition.get('required', [])
        optional = spec.get('optional', [])
        require(set(required) <= set(value) <= set(required) | set(optional),
                'READINESS_ARGUMENT_SHAPE', field=path, required=required, optional=optional)

    def resolve(self, value, spec, path, proofs):
        require(bool(spec), 'READINESS_UNCLASSIFIED_FIELD', field=path)
        if isinstance(value, Source):
            actual = self.value(value)
            proofs.append({'field':path,'mode':'source','response':value.response,
                           'path':list(value.path),'response_sha256':self.digests[value.response]})
            # A source can supply a scalar to either a source or authored field.
            # Containers still recurse so a sourced object cannot hide bad keys.
            if not isinstance(actual, (dict,list)):
                return actual
            require('source' in spec, 'READINESS_CONTAINER_REQUIRES_FIELDS', field=path)
            return actual
        if 'source' in spec:
            if ('authored' in spec and spec.get('same_batch')=='declared_name' and
                    isinstance(value,str) and re.fullmatch(spec['authored_pattern'],value) and
                    value in self.batch_declarations):
                proofs.append({'field':path,'mode':'authored','contract':spec})
                return value
            if isinstance(value,list):
                return [self.resolve(v,spec,path+'[]',proofs) for v in value]
            raise Refusal('READINESS_SOURCE_NOT_DELIVERED', field=path, contract=spec)
        if 'authored' in spec:
            require(value is None or isinstance(value,(str,int,float,bool,list,dict)),
                    'READINESS_ARGUMENT_SHAPE', field=path)
            if isinstance(value,list):return [self.resolve(item,spec,path+'[]',proofs) for item in value]
            if isinstance(value,dict):return {key:self.resolve(item,spec,path+'.'+key,proofs) for key,item in value.items()}
            proofs.append({'field':path,'mode':'authored','contract':spec})
            return copy.deepcopy(value)
        if 'enum' in spec:
            require(value in spec['enum'], 'READINESS_ARGUMENT_SHAPE', field=path)
            proofs.append({'field':path,'mode':'authored','contract':{'enum':spec['enum']}})
            return value
        if 'enum_items' in spec:
            require(isinstance(value,list) and all(v in spec['enum_items'] for v in value),
                    'READINESS_ARGUMENT_SHAPE',field=path)
            proofs.append({'field':path,'mode':'authored','contract':{'enum_items':spec['enum_items']}})
            return copy.deepcopy(value)
        kind = spec.get('type','')
        if 'array of operations' in kind:
            require(isinstance(value,list), 'READINESS_ARGUMENT_SHAPE',field=path)
            return [self.edit(v,path+f'[{i}]',proofs) for i,v in enumerate(value)]
        if 'array of ' in kind:
            require(isinstance(value,list), 'READINESS_ARGUMENT_SHAPE',field=path)
            name = kind.split('array of ',1)[1].split()[0]
            require(name in self.reference['types'], 'READINESS_UNCLASSIFIED_FIELD',field=path,contract=spec)
            return [self.typed(v,name,path+f'[{i}]',proofs) for i,v in enumerate(value)]
        if kind in (self.reference or {}).get('types', {}):
            return self.typed(value,kind,path,proofs)
        if kind == 'nonempty object' and 'allowed' in spec:
            require(isinstance(value,dict) and value and set(value)<=set(spec['allowed']),
                    'READINESS_ARGUMENT_SHAPE',field=path)
            values = spec.get('values')
            require(isinstance(values,str) and 'authored' in values,
                    'READINESS_UNCLASSIFIED_FIELD',field=path,contract=spec)
            return {k:self.resolve(v,{'authored':values},path+'.'+k,proofs) for k,v in value.items()}
        raise Refusal('READINESS_UNCLASSIFIED_FIELD',field=path,contract=spec)

    def typed(self, value, name, path, proofs):
        spec = self.reference['types'][name]
        if 'required' in spec:
            self.shape(value,spec,path)
        elif 'one_of' in spec:
            shapes=[s for s in spec['one_of'] if isinstance(value,dict) and
                    set(s['required'])<=set(value)<=set(s['required']+s['optional'])]
            require(len(shapes)==1,'READINESS_ARGUMENT_SHAPE',field=path)
        else:
            raise Refusal('READINESS_UNCLASSIFIED_FIELD',field=path,contract=spec)
        common = spec.get('values',{})
        return {key:self.resolve(item,spec.get(key,common),path+'.'+key,proofs)
                for key,item in value.items()}

    def edit(self, value, path, proofs):
        require(isinstance(value,dict) and value.get('kind') in self.reference['operations'],
                'READINESS_ARGUMENT_SHAPE',field=path+'.kind')
        kind=value['kind'];shape=self.reference['operations'][kind]
        self.shape(value,shape,path)
        fields=self.reference['types'][shape['fields']]
        proofs.append({'field':path+'.kind','mode':'authored','contract':{'enum':list(self.reference['operations'])}})
        return {'kind':kind,**{key:self.resolve(item,fields.get(key,{}),path+'.'+key,proofs)
                             for key,item in value.items() if key!='kind'}}
