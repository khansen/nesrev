"""Generation-bound Markdown operations; no source, executable or mixed-file writes."""
from pathlib import Path, PurePosixPath
from difflib import SequenceMatcher
import re
import hashlib
from . import edit_contract as contract

OPERATION_SCHEMAS={
    'document_write':contract.fields('kind path preimage reason text', fields='document_fields'),
    'document_patch':contract.fields('kind path preimage reason start end range_preimage text', fields='document_fields'),
    'document_delete':contract.fields('kind path preimage reason', fields='document_fields')}
KINDS=frozenset(OPERATION_SCHEMAS)
REFERENCE_TYPES={'document_fields':{
    'path':{'authored':'registered project-relative docs/*.md path; never source, inventory, reviews or project root'},
    'preimage':{'source':'document.preimage; null only when document.exists is false'},
    'reason':{'authored':'nonempty rationale, at most 2000 characters'},
    'text':{'authored':'complete UTF-8 Markdown, at most 262144 bytes, no NUL'},
    'start':{'source':'document_slice.start, zero-based line index'},
    'end':{'source':'document_slice.end, exclusive line index'},
    'range_preimage':{'source':'document_slice.range_preimage'},
    'document_patch':{'constraint':'text replaces only [start,end); the 262144-byte limit applies to replacement text, not the unchanged document'},
    'document_delete':{'constraint':'existing noncanonical document only'}}}
ERRORS=frozenset('''DOCUMENT_PATH_FORBIDDEN DOCUMENT_PREIMAGE_MISMATCH
    DOCUMENT_SCHEMA DOCUMENT_NOT_FOUND DOCUMENT_DUPLICATE_OPERATION
    DOCUMENT_DELETE_CANONICAL_FORBIDDEN DOCUMENT_PATH_CASE_MISMATCH'''.split())
CANONICAL=frozenset(name.casefold() for name in ('docs/crosswalk/TERMINOLOGY_CROSSWALK.md',
    'docs/reverse_engineering/ONBOARDING.md','docs/reverse_engineering/QUICK_REFERENCE.md',
    'docs/reverse_engineering/MEMORY_MAP.md','docs/reverse_engineering/SEMANTIC_CLAIMS.md'))


def require(ok,code):
    if not ok:raise ValueError(code)


def sha(data):return hashlib.sha256(data).hexdigest() if data is not None else None


def path_allowed(path,project,source,ownership):
    contract.value(isinstance(path,str),'operations[].path',{'type':'string'},'DOCUMENT_SCHEMA')
    require(path.startswith(project) and
        all(part not in ('','.','..') and not part.startswith('.') for part in path.split('/')) and
        not any(c in path for c in '\\\x00\r\n'), 'DOCUMENT_PATH_FORBIDDEN')
    kind=ownership(path,project,source)
    if kind=='mixed':raise ValueError('MIXED_FILE_REQUIRES_TYPED_UPDATE')
    if kind=='generated':raise ValueError('GENERATED_PATH_SERVICE_OWNED')
    relative=path[len(project):].casefold()
    require(kind=='authored' and relative.startswith('docs/') and relative.endswith('.md')
            and '/inventory/' not in relative, 'DOCUMENT_PATH_FORBIDDEN')


def selected(operations,project,source,ownership):
    found=[];seen=set();spellings={}
    for op in operations:
        if op.get('kind') not in KINDS:continue
        contract.check(op,OPERATION_SCHEMAS[op['kind']],'DOCUMENT_SCHEMA')
        path_allowed(op['path'],project,source,ownership)
        folded=op['path'].casefold()
        require(folded not in seen,'DOCUMENT_DUPLICATE_OPERATION');seen.add(folded)
        parts=PurePosixPath(op['path']).parts
        for end in range(1,len(parts)+1):
            prefix='/'.join(parts[:end]);key=prefix.casefold()
            require(spellings.setdefault(key,prefix)==prefix,'DOCUMENT_PATH_CASE_MISMATCH')
        require(isinstance(op['reason'],str) and bool(op['reason'].strip()) and len(op['reason'])<=2000,'DOCUMENT_SCHEMA')
        require(op['preimage'] is None or isinstance(op['preimage'],str) and re.fullmatch('[0-9a-f]{64}',op['preimage']), 'DOCUMENT_SCHEMA')
        if op['kind'] in ('document_write','document_patch'):
            require(isinstance(op['text'],str) and '\x00' not in op['text'] and len(op['text'].encode())<=262144,'DOCUMENT_SCHEMA')
            if op['kind']=='document_patch':
                contract.value(type(op['start']) is int and type(op['end']) is int and 0<=op['start']<=op['end'],
                    'operations[].start/end',{'rule':'zero-based, end-exclusive line range'},'DOCUMENT_SCHEMA')
                contract.value(isinstance(op['range_preimage'],str) and re.fullmatch('[0-9a-f]{64}',op['range_preimage']) is not None,
                    'operations[].range_preimage',REFERENCE_TYPES['document_fields']['range_preimage'],'DOCUMENT_SCHEMA')
        else:
            relative=op['path'][len(project):].casefold()
            require(relative not in CANONICAL and not PurePosixPath(relative).name.endswith('_dx_systems.md'),
                    'DOCUMENT_DELETE_CANONICAL_FORBIDDEN')
            contract.value(op['preimage'] is not None,'operations[].preimage',
                REFERENCE_TYPES['document_fields']['preimage'],'DOCUMENT_PREIMAGE_MISMATCH')
        found.append(op)
    return found


def check_spelling(checkout,path):
    # Enumerating actual names also catches case variants on case-sensitive hosts.
    parent=Path(checkout)
    for part in PurePosixPath(path).parts:
        if not parent.exists():break
        require(parent.is_dir(),'DOCUMENT_PATH_FORBIDDEN')
        matches=[entry.name for entry in parent.iterdir() if entry.name.casefold()==part.casefold()]
        require(not matches or matches==[part],'DOCUMENT_PATH_CASE_MISMATCH')
        parent=parent/part


def read(checkout,manifest,path):
    target=Path(checkout)/path
    require(target.resolve()==target.absolute() and not target.is_symlink(),'DOCUMENT_PATH_FORBIDDEN')
    check_spelling(checkout,path)
    expected=manifest.get(path)
    if expected is None:
        require(not target.exists(),'DOCUMENT_PATH_FORBIDDEN')
        return None
    require(target.is_file(),'DOCUMENT_NOT_FOUND')
    data=target.read_bytes();require(sha(data)==expected,'DOCUMENT_PREIMAGE_MISMATCH')
    data.decode('utf-8')
    return data


def prepare(checkout,manifest,operations,project,source,ownership):
    result=[]
    for op in selected(operations,project,source,ownership):
        before=read(checkout,manifest,op['path'])
        contract.value(sha(before)==op['preimage'],'operations[].preimage',
            REFERENCE_TYPES['document_fields']['preimage'],'DOCUMENT_PREIMAGE_MISMATCH')
        after=op.get('text').encode() if op['kind']=='document_write' else None
        if op['kind']=='document_patch':
            contract.value(before is not None,'operations[].path',{'rule':'patch requires an existing document'},'DOCUMENT_NOT_FOUND')
            lines=before.decode().splitlines(keepends=True)
            start,end=op['start'],op['end']
            contract.value(end<=len(lines),'operations[].end',{'maximum':len(lines)},'DOCUMENT_SCHEMA')
            contract.value(sha(''.join(lines[start:end]).encode())==op['range_preimage'],
                'operations[].range_preimage',REFERENCE_TYPES['document_fields']['range_preimage'],'DOCUMENT_PREIMAGE_MISMATCH')
            after=(''.join(lines[:start])+op['text']+''.join(lines[end:])).encode()
        result.append({'path':op['path'],'before':before,'after':after,'reason':op['reason']})
    return result


def describe(item):
    before=item['before'].decode().splitlines() if item['before'] is not None else []
    after=item['after'].decode().splitlines() if item['after'] is not None else []
    hunks=[{'before_line':i+1,'after_line':j+1,'before_lines':before[i:end_i],'after_lines':after[j:end_j]}
           for tag,i,end_i,j,end_j in SequenceMatcher(None,before,after,autojunk=False).get_opcodes()
           if tag!='equal']
    def view(data,side):
        if data is None:return None
        lines=data.decode().splitlines()
        return {'sha256':sha(data),'line_count':len(lines),
                'changed_line_count':sum(len(h[side+'_lines']) for h in hunks),
                'total_hunks':sum(bool(h[side+'_lines']) for h in hunks),
                'omitted_hunks':0,'first_omitted_line':None,'truncated':False}
    return {'kind':'authored_document','path':item['path'],'reason':item['reason'],
            'before':view(item['before'],'before'),'after':view(item['after'],'after'),
            'hunks':hunks,'total_hunks':len(hunks),'omitted_hunks':0,
            'line_terminators_changed':item['before'] is not None and item['after'] is not None
                and before==after and item['before']!=item['after'],
            'complete_view':'document operation with generation, path, offset and limit'}
