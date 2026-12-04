"""Lossless indexed JSON DAGs for the two frozen pure source calculations.

No archive/compression format is used. Integer node references share identical
JSON values. A streamed standard JSON encoder must reconstruct the exact raw
byte count and SHA-256 before an index receives a successful receipt.
"""
from pathlib import Path
import gc
import hashlib
import json
import math
import os

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/native-explicit-projection-indexed-v1'
INPUTS = [
 ('frontier','evidence/native-explicit-projection-frontier-v1/frontier.json',119281990,'2a8fd2cc0391f11f13d7ce4215c99192764487f68fd92853c50fafa12b04ce60'),
 ('projection','evidence/native-explicit-symbolic-projection-v1/projection.json',223208608,'20b330145b4d57be6a98d881b105a5c9f28a6c1dfaa9d57af3fc00f0a83ade59'),
]

def require(ok, why):
    if not ok:
        raise ValueError(why)

def hash_file(path):
    h=hashlib.sha256();n=0
    with path.open('rb') as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            h.update(b);n+=len(b)
    return n,h.hexdigest()

def strict(stream):
    def pairs(xs):
        result={}
        for k,v in xs:
            require(k not in result,'duplicate JSON key')
            result[k]=v
        return result
    return json.load(stream,object_pairs_hook=pairs,
        parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))

def encode(value):
    nodes=[];ids={}
    def node(v):
        if v is None:key=('null',)
        elif type(v) is bool:key=('bool',v)
        elif type(v) is int:key=('integer',v)
        elif type(v) is float:
            require(math.isfinite(v),'nonfinite float')
            key=('float',v.hex())
        elif type(v) is str:key=('string',v)
        elif type(v) is list:key=('array',tuple(node(x) for x in v))
        elif type(v) is dict:
            require(all(type(k) is str for k in v),'JSON object key')
            key=('object',tuple((k,node(v[k])) for k in sorted(v)))
        else:raise ValueError('non-JSON value')
        if key in ids:return ids[key]
        ident=len(nodes);ids[key]=ident
        nodes.append(list(key))
        return ident
    root=node(value)
    return dict(schema='lossless_plain_JSON_value_DAG_v1',root=root,nodes=nodes)

def decode(index):
    require(type(index) is dict and set(index)=={'schema','root','nodes'},'closed DAG schema')
    require(index['schema']=='lossless_plain_JSON_value_DAG_v1','DAG tag')
    rows=index['nodes'];require(type(rows) is list and rows,'nonempty node array')
    values=[];edges=[]
    for i,row in enumerate(rows):
        require(type(row) is list and row,'node array')
        kind=row[0];children=[]
        if kind=='null':
            require(len(row)==1,'null arity');value=None
        else:
            require(len(row)==2,'node arity');item=row[1]
            if kind=='bool':require(type(item) is bool,'primitive bool');value=item
            elif kind=='integer':require(type(item) is int,'primitive integer');value=item
            elif kind=='float':
                require(type(item) is str,'float hex');value=float.fromhex(item)
                require(math.isfinite(value) and value.hex()==item,'canonical finite float')
            elif kind=='string':require(type(item) is str,'primitive string');value=item
            elif kind in ['array','object']:
                require(type(item) in [list,tuple],'child array')
                children=list(item) if kind=='array' else [p[1] for p in item if type(p) in [list,tuple] and len(p)==2]
                require(len(children)==len(item),'object pair shape')
                require(all(type(c) is int and 0<=c<i for c in children),'topological primitive child reference')
                if kind=='array':value=[values[c] for c in children]
                else:
                    keys=[p[0] for p in item]
                    require(all(type(k) is str for k in keys) and keys==sorted(set(keys)),'unique ordered object keys')
                    value={k:values[c] for k,c in item}
            else:raise ValueError('unknown node kind')
        values.append(value);edges.append(children)
    root=index['root'];require(type(root) is int and 0<=root<len(rows),'root reference')
    seen=set();pending=[root]
    while pending:
        i=pending.pop()
        if i not in seen:seen.add(i);pending.extend(edges[i])
    require(len(seen)==len(rows),'unreachable trailing data')
    return values[root]

def streamed_pretty_hash(value):
    h=hashlib.sha256();length=0
    encoder=json.JSONEncoder(indent=2,sort_keys=True,ensure_ascii=True,allow_nan=False)
    for part in encoder.iterencode(value):
        b=part.encode('utf-8');h.update(b);length+=len(b)
    h.update(b'\n');length+=1
    return length,h.hexdigest()

def write_json(path,value):
    encoder=json.JSONEncoder(sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False)
    with path.open('x',encoding='utf-8') as f:
        for part in encoder.iterencode(value):f.write(part)
        f.write('\n');f.flush();os.fsync(f.fileno())
    path.chmod(0o444)

def tests():
    value={'bool':True,'int':1,'float':1.0,'zero':-0.0,'null':None,'unicode':'∃ λ',
           'arrays':[[{'same':[1,2]}],[{'same':[1,2]}]],'empty':{}}
    index=encode(value);require(streamed_pretty_hash(decode(index))==streamed_pretty_hash(value),'positive typed fixture')
    invalid=[
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=0,nodes=[['integer',True]]),
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=0,nodes=[['array',[0]]]),
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=1,nodes=[['null'],['object',[['x',0],['x',0]]]]),
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=True,nodes=[['null']]),
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=0,nodes=[['null'],['string','unused']]),
        dict(schema='lossless_plain_JSON_value_DAG_v1',root=0,nodes=[['float','nan']]),
    ]
    for case in invalid:
        try:decode(case)
        except ValueError:pass
        else:raise ValueError('malformed DAG fixture accepted')
    return dict(positive_typed_roundtrip=1,negative_cases=len(invalid))

def run():
    OUT.mkdir(exist_ok=False)
    fixtures=tests();receipts=[]
    for label,relative,size,digest in INPUTS:
        path=C/relative
        require(path.resolve()==path,'original lexical path')
        before=path.stat()
        identity=lambda s:[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
        require(hash_file(path)==(size,digest),'original byte pin')
        with path.open() as f:value=strict(f)
        index=encode(value);del value;gc.collect()
        destination=OUT/(label+'.indexed.json')
        write_json(destination,index)
        del index;gc.collect()
        # Read back the exact retained index before reconstructing; do not
        # certify only the in-memory object that preceded publication.
        with destination.open() as f:retained=strict(f)
        reconstructed=decode(retained)
        observed=streamed_pretty_hash(reconstructed)
        require(observed==(size,digest),'raw reconstruction differs')
        del reconstructed;node_count=len(retained['nodes']);del retained;gc.collect()
        require(identity(path.stat())==identity(before) and hash_file(path)==(size,digest),'original changed')
        indexed_size,indexed_sha=hash_file(destination)
        receipts.append(dict(label=label,original_path=relative,original_bytes=size,original_sha256=digest,
            index_path=str(destination.relative_to(C)),index_bytes=indexed_size,index_sha256=indexed_sha,
            unique_JSON_nodes=node_count,streamed_reconstruction_bytes=observed[0],
            streamed_reconstruction_sha256=observed[1],exact_original_raw_bytes_reconstructed=True,
            original_unchanged=True,archive_or_compression=False))
        print(json.dumps(receipts[-1]),flush=True)
    source=Path(__file__).read_bytes();(OUT/'index-source.py').write_bytes(source);(OUT/'index-source.py').chmod(0o444)
    report=dict(schema='native_explicit_lossless_JSON_index_receipt_v1',source_sha256=hashlib.sha256(source).hexdigest(),
        fixtures=fixtures,records=receipts,actual_native_or_runtime_operation=False,
        proof_acceptance=False,runtime_acceptance=False,full_port_complete=False)
    write_json(OUT/'reconstruction-receipt.json',report)
    members={p.name:dict(zip(['bytes','sha256'],hash_file(p))) for p in OUT.iterdir()}
    write_json(OUT/'manifest.json',dict(schema='native_explicit_lossless_JSON_index_manifest_v1',files=members,
        archive_or_compression=False,proof_acceptance=False,runtime_acceptance=False,full_port_complete=False))
    print(json.dumps(dict(manifest_bytes=hash_file(OUT/'manifest.json')[0],manifest_sha256=hash_file(OUT/'manifest.json')[1])))

if __name__=='__main__':run()
