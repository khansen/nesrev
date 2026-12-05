"""Offline, response-derived editor/reviewer rehearsal over the real MCP bridge."""
import collections
import json
import math
import os
from pathlib import Path
import selectors
import subprocess
import sys
import time

from structured_readiness_contract import Contract, Source, Refusal, canonical, require, encode_request


class Transport:
    """A service process, never a native model client or a provider connection."""
    def __init__(self, session, role, code, *, interpreter=sys.executable, timeout=600):
        self.number=0; self.timeout=timeout;self.contract=None;self.sent=[]
        self.process=subprocess.Popen([interpreter,'-B',str(Path(code)/'scripts/structured_pass_bridge.py'),
            '--mcp',str(session),role,'corridor'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,text=True,bufsize=1,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1'})

    def rpc(self, method, params=None, *, checked=None):
        if method=='tools/call':
            require(self.contract is not None and checked is not None,'READINESS_UNCHECKED_DISPATCH')
            operation,arguments=checked
            resolved,_=self.contract.request(operation,arguments)
            require(params=={'name':'operation','arguments':{'operation':operation,'arguments':resolved}},
                    'READINESS_UNCHECKED_DISPATCH')
        else:require(method=='tools/list' and self.contract is None,'READINESS_UNCHECKED_DISPATCH')
        self.number+=1
        request={'jsonrpc':'2.0','id':self.number,'method':method}
        if params is not None:request['params']=params
        raw=json.dumps(request)+'\n'
        self.process.stdin.write(raw);self.process.stdin.flush()
        with selectors.DefaultSelector() as watch:
            watch.register(self.process.stdout,selectors.EVENT_READ)
            require(bool(watch.select(self.timeout)),'READINESS_BRIDGE_TIMEOUT')
        wire=self.process.stdout.readline()
        require(bool(wire),'READINESS_BRIDGE_EXITED',returncode=self.process.poll())
        value=json.loads(wire)
        require(value.get('id')==self.number and 'error' not in value,'READINESS_BRIDGE_PROTOCOL')
        if method=='tools/call':self.sent.append({'request':params['arguments'],
            'request_bytes':len(raw.encode()),'response_bytes':len(wire.encode())})
        return value['result'],len(raw.encode()),len(wire.encode())

    def close(self):
        if self.process.poll() is None:
            self.process.stdin.close()
            try:self.process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                self.process.terminate();self.process.wait(timeout=5)
        error=self.process.stderr.read()
        require(self.process.returncode==0,'READINESS_BRIDGE_EXITED',returncode=self.process.returncode,
                diagnostic=error[-2000:])


class Budget:
    def __init__(self, allowance, obligations, *, lifecycle_tokens=48000,
                 bytes_per_1000_tokens=2035, page_maximum=24576, question_bytes=409600, requests=8):
        require(type(allowance) is int and allowance>0,'READINESS_ALLOWANCE_REQUIRED')
        self.allowance=allowance;self.obligations=dict(obligations)
        self.lifecycle_tokens=lifecycle_tokens;self.rate=bytes_per_1000_tokens
        self.page_maximum=page_maximum;self.question_bytes=question_bytes;self.requests=requests
        self.questions={};self.evidence_bytes=0;self.lifecycle_bytes=0

    def before(self, obligation, operation, arguments):
        require(obligation in self.obligations,'READINESS_OBLIGATION_UNKNOWN',obligation=obligation)
        bucket=self.obligations[obligation]
        require(bucket in ('startup','evidence','lifecycle'),'READINESS_BUDGET_CLASS')
        question=self.questions.setdefault(obligation,{'queries':set(),'bytes':0,'request_bytes':0,'calls':0})
        query=canonical([operation,{k:v for k,v in arguments.items() if k not in ('offset','continuation')}])
        require(len(question['queries']|{query})<=self.requests,'READINESS_REQUEST_LIMIT',obligation=obligation)
        require(question['bytes']+self.page_maximum<=self.question_bytes,
                'READINESS_QUESTION_VOLUME',obligation=obligation)
        if bucket=='evidence':
            require(self.evidence_bytes+self.page_maximum<=self.allowance,
                    'READINESS_CONVERSATION_VOLUME',obligation=obligation)
        if bucket=='lifecycle':
            require(self.evidence_bytes+self.page_maximum<=self.allowance,
                    'READINESS_CONVERSATION_VOLUME',obligation=obligation)
            request_reservation=len(json.dumps({'jsonrpc':'2.0','id':999999999,'method':'tools/call',
                'params':{'name':'operation','arguments':{'operation':operation,'arguments':arguments}}}).encode())+1
            # corridor_capacity.price reserves the next response separately
            # from lifecycle_tokens. Do not charge the same page to both.
            require(math.ceil((self.lifecycle_bytes+request_reservation)*1000/self.rate)<=self.lifecycle_tokens,
                    'READINESS_LIFECYCLE_VOLUME',obligation=obligation)
        return query

    def after(self, obligation, query, request_bytes, response_bytes):
        require(response_bytes<=self.page_maximum,'READINESS_RESPONSE_TOO_LARGE')
        question=self.questions[obligation]
        question['queries'].add(query);question['bytes']+=response_bytes
        question['request_bytes']+=request_bytes;question['calls']+=1
        bucket=self.obligations[obligation]
        if bucket=='evidence':self.evidence_bytes+=response_bytes
        elif bucket=='lifecycle':self.lifecycle_bytes+=response_bytes+request_bytes
        require(self.evidence_bytes<=self.allowance and
                math.ceil(self.lifecycle_bytes*1000/self.rate)<=self.lifecycle_tokens,
                'READINESS_CONVERSATION_VOLUME',obligation=obligation)

    def report(self):
        return {'investigation_bytes':self.evidence_bytes,'allowance_bytes':self.allowance,
            'lifecycle_bytes':self.lifecycle_bytes,
            'lifecycle_estimated_tokens':math.ceil(self.lifecycle_bytes*1000/self.rate),
            'lifecycle_token_reserve':self.lifecycle_tokens,'lifecycle_bytes_per_1000_tokens':self.rate,
            'next_response_reserved_bytes':self.page_maximum,
            'next_response_reservation':'separate from lifecycle, as in corridor_capacity.price',
            'questions':{key:{**{k:v for k,v in row.items() if k!='queries'},
                'logical_requests':len(row['queries']),'limit_bytes':self.question_bytes,
                'limit_requests':self.requests,'bucket':self.obligations[key]}
                for key,row in self.questions.items()}}


class Client:
    def __init__(self, transport, role, budget):
        self.transport=transport;self.role=role;self.budget=budget;self.calls=[];self.inputs={}
        listing,_,_=transport.rpc('tools/list')
        self.contract=Contract(listing,role)
        transport.contract=self.contract

    def call(self, obligation, operation, arguments):
        resolved,proof=self.contract.request(operation,arguments)
        query=self.budget.before(obligation,operation,resolved)
        envelope,request_bytes,wire_bytes=self.transport.rpc('tools/call',
            {'name':'operation','arguments':{'operation':operation,'arguments':resolved}},
            checked=(operation,arguments))
        content=envelope.get('content',[])
        require(len(content)==1 and content[0].get('type')=='text','READINESS_TEXT_RESPONSE_REQUIRED')
        value=json.loads(content[0]['text'])
        require(value.get('volume',{}).get('response_bytes')==wire_bytes,'READINESS_VOLUME_COUNTER')
        response=self.contract.record(value,{'operation':operation,'arguments':resolved})
        self.calls.append({'obligation':obligation,'operation':operation,'arguments':resolved,
            'request_template':encode_request(arguments),
            'argument_proof':proof,'response':response,'response_sha256':self.contract.digests[response],
            'request_bytes':request_bytes,'response_bytes':wire_bytes,
            'error':value.get('error'),'error_class':value.get('error_class')})
        # Retain the response even if its actual size exhausts the lifecycle
        # allocation. The separately reserved next page made receipt safe.
        self.budget.after(obligation,query,request_bytes,wire_bytes)
        if value.get('error'):
            raise Refusal('READINESS_SERVICE_REFUSAL',error=value['error'],error_class=value.get('error_class'))
        return response

    def value(self, source):return self.contract.value(source)

    def pages(self, obligation, operation, arguments, *, record_count=None):
        result=[];request=dict(arguments);seen=0
        if record_count is not None:
            record_count=self.value(record_count)
            require(type(record_count) is int and record_count>0,'READINESS_RECIPE_BOUNDARY')
        while True:
            response=self.call(obligation,operation,request);result.append(response)
            if record_count is not None:
                seen+=len(self.value(Source(response,('records',))))
                require(seen<=record_count,'READINESS_RECIPE_BOUNDARY')
                if seen==record_count:return result
            if self.value(Source(response,('next_offset',))) is None:return result
            request={**arguments,'offset':Source(response,('next_offset',))}
            if record_count is not None:
                # Pagination limits are authored under the delivered contract;
                # the recipe itself supplies the boundary and initial limit.
                initial=self.value(arguments['limit'])
                if record_count-seen<initial:request['limit']=record_count-seen

    def bootstrap(self):
        status=self.call('startup-discovery','status',{})
        self.generation=Source(status,('generation',))
        listing=self.pages('input-discovery','inputs',{'generation':self.generation})
        for response in listing:
            for n,row in enumerate(self.value(Source(response,('records',)))):
                self.inputs[row['id']]=Source(response,('records',n,'id'))
        self.read_input('operation-reference','startup-reference')
        return status

    def read_input(self, ident, obligation, *, typed=False):
        require(ident in self.inputs,'READINESS_INPUT_NOT_DELIVERED',input_id=ident)
        pages=self.pages(obligation,'input',{'generation':self.generation,'input_id':self.inputs[ident]})
        if typed:return pages
        if ident=='operation-reference':return self.contract.assemble_input(pages)
        return pages

    def report(self):
        return {'role':self.role,'calls':self.calls,'budget':self.budget.report(),
            'transport_calls':self.transport.sent,
            'response_origins':self.contract.origins,'response_hashes':self.contract.digests,
            'native_invocations':0,'provider_calls':0}
