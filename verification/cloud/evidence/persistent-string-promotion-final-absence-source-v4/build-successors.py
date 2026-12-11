"""Source-only additive collector/writer generation. Never import operational modules."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
HERE=E/'persistent-string-promotion-final-absence-source-v4'
def digest(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('xb')as f:f.write(b)
    return {'path':str(p),'sha256':digest(b)}
def record(p,v):return put(p,encode(v))
def parse(b):return ast.parse(b)
def nodekey(n):return ast.dump(n,include_attributes=False)
def assignment(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
def rewrite(raw,changes):
    lines=raw.splitlines(keepends=True);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    selected={k:[]for k in changes};edits=[]
    for n in parse(raw).body:
        k=assignment(n)
        if k in selected:
            selected[k].append(n)
            edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(k+'='+changes[k]).encode()))
    assert all(len(ns)==1 for ns in selected.values()),'exact single assignments'
    for a,b,new in sorted(edits,reverse=True):raw=raw[:a]+new+raw[b:]
    result={k:[]for k in changes}
    for n in parse(raw).body:
        k=assignment(n)
        if k in result:result[k].append(n)
    for k,ns in result.items():assert len(ns)==1 and nodekey(ns[0].value)==nodekey(ast.parse(changes[k],mode='eval').body),k
    return raw
def conservation(before,after,changes,changed_functions=()):
    a=parse(before);b=parse(after)
    da={n.name:nodekey(n)for n in a.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    db={n.name:nodekey(n)for n in b.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    assert set(da)==set(db)
    altered={k for k in da if da[k]!=db[k]};assert altered==set(changed_functions),altered
    rest=lambda t:[nodekey(n)for n in t.body if assignment(n)not in changes and not(isinstance(n,(ast.FunctionDef,ast.ClassDef))and n.name in changed_functions)]
    assert rest(a)==rest(b)
    return {'changed_assignments':sorted(changes),'changed_functions':sorted(altered),'unchanged_definitions':sorted(set(da)-altered),'other_module_AST_identical':True}
def template(old,new,name,replace):
    value=json.loads((old/name).read_bytes())
    def visit(v):
        if type(v)is str:return replace.get(v,v)
        if type(v)is list:return [visit(x)for x in v]
        if type(v)is dict:return {k:visit(x)for k,x in v.items()}
        return v
    return record(new/name,visit(value))

old=E/'persistent-string-promotion-final-absence-source-v3';new=HERE
source=old/'collector.py';raw=source.read_bytes();assert digest(raw)=='79a99e9ce7cc32608148042bb069d8728119a59d1dae9741115fdbab8b954f8a'
changes={
 'SELF':"E/'persistent-string-promotion-final-absence-source-v4/collector.py'",
 'OUT':"E/'persistent-string-promotion-final-absence-v5'",
 'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v5.json'",
 'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v4.json'",
 'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'",
 'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'",
 'RECOVERY':"E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py'",
 'RECOVERY_SHA':repr('424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685')}
out=rewrite(raw,changes)
literal_changes={b"value['post_disposition_sessions'],[72360,87689]":b"value['post_disposition_sessions'],[35992,46479,72360,87689]",b'len(leaders)==236':b'len(leaders)==351',b'len(pids)==20':b'len(pids)==33'}
for a,b in literal_changes.items():assert out.count(a)==1;out=out.replace(a,b)
cons=conservation(raw,out,changes,('validate_prepared',));cons['literal_changes']={a.decode():b.decode()for a,b in literal_changes.items()}
reversed_out=out
for a,b in literal_changes.items():reversed_out=reversed_out.replace(b,a)
assert conservation(raw,reversed_out,changes)['changed_functions']==[]
ref=put(new/'collector.py',out)
mapping={str(source):ref['path'],digest(raw):ref['sha256'],str(C/'persistent-string-promotion-final-absence-root-disposition-v3.json'):str(C/'persistent-string-promotion-final-absence-root-disposition-v5.json'),str(C/'persistent-string-promotion-final-absence-root-source-review-v3.json'):str(C/'persistent-string-promotion-final-absence-root-source-review-v4.json'),str(E/'persistent-string-promotion-boundary-bindings-v9/preparation-result.json'):str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'),str(E/'persistent-string-promotion-final-absence-root-launch-v2/tool-terminal-collection.json'):str(E/'persistent-string-promotion-final-absence-root-launch-v5/tool-terminal-collection.json'),str(E/'persistent-string-promotion-final-absence-v2/outcome.json'):str(E/'persistent-string-promotion-final-absence-v5/outcome.json')}
refs={name:template(old,new,name,mapping)for name in ('command-template.json','root-disposition-template.json','terminal-collection-contract.json')}
record(new/'conservation.json',cons);put(new/'collector-delta.diff',''.join(difflib.unified_diff(raw.decode().splitlines(True),out.decode().splitlines(True),fromfile=str(source),tofile=ref['path'])).encode())
collector=record(new/'source-generation.json',{'schema':'persistent_string_promotion_final_absence_source_generation_v4','source':ref,'predecessor':{'path':str(source),'sha256':digest(raw)},'templates':refs,'actual_preparation_or_scan_performed':False,'proof_acceptance':False,'full_port_complete':False})

old=E/'persistent-string-promotion-gate-materialization-source-v1';new=E/'persistent-string-promotion-gate-materialization-source-v2'
source=old/'materialize.py';raw=source.read_bytes();assert digest(raw)=='8bc23aad9e98ace228a766693bf2c76033358b9d951a83db7becfc019e02ceb4'
changes={
 'SELF':"E/'persistent-string-promotion-gate-materialization-source-v2/materialize.py'",
 'ATTEMPT':"E/'persistent-string-promotion-gate-materialization-v5'",
 'REQUEST':"C/'persistent-string-promotion-gate-materialization-root-request-v5.json'",
 'ROOT_REVIEW':"C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json'",
 'CAPSULE':"C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json'",
 'REPORT':"E/'persistent-string-promotion-final-boundary-review-v5/independent-final-boundary-review.json'",
 'PREPARATION_ACCEPTANCE':"C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'",
 'BOUNDARY_ACCEPTANCE':"C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json'",
 'BOUNDARY_COLLECTION':"E/'persistent-string-promotion-final-boundary-review-root-launch-v5/tool-terminal-collection.json'",
 'DEST':"E/'persistent-string-promotion-boundary-bindings-v5'",
 'MATERIALIZER':"E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.py'",
 'MATERIALIZER_SHA':repr('43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'),
 'MATERIALIZER_REVIEW':"C/'persistent-string-promotion-boundary-builder-root-source-review-v5.json'",
 'MATERIALIZER_REVIEW_SHA':repr('da66045b9ed8f9f6bfdba74a6b1875a5cac07ae8e55d6a8ac99caf88105aed72')}
out=rewrite(raw,changes);cons=conservation(raw,out,changes);assert len(cons['unchanged_definitions'])==32
ref=put(new/'materialize.py',out)
mapping={str(source):ref['path'],digest(raw):ref['sha256'],str(C/'persistent-string-promotion-gate-materialization-root-request-v1.json'):str(C/'persistent-string-promotion-gate-materialization-root-request-v5.json'),str(E/'persistent-string-promotion-gate-materialization-root-launch-v1/tool-terminal-collection.json'):str(E/'persistent-string-promotion-gate-materialization-root-launch-v5/tool-terminal-collection.json'),str(E/'persistent-string-promotion-gate-materialization-v1/outcome.json'):str(E/'persistent-string-promotion-gate-materialization-v5/outcome.json')}
refs={name:template(old,new,name,mapping)for name in ('command-template.json','root-request-template.json','terminal-collection-contract.json')}
guard=E/'persistent-string-promotion-recovery-gate-source-v10/guard-command-template.json';rawguard=guard.read_bytes();assert digest(rawguard)=='a1108d21616e03893af9416609a269dc0a81425b1ae1f0885d35fc15decb7cc3'
refs['guard-command-template.json']=put(new/'guard-command-template.json',rawguard)
record(new/'conservation.json',cons);put(new/'materialize-delta.diff',''.join(difflib.unified_diff(raw.decode().splitlines(True),out.decode().splitlines(True),fromfile=str(source),tofile=ref['path'])).encode())
writer=record(new/'source-generation.json',{'schema':'persistent_string_promotion_gate_materialization_source_generation_v2','source':ref,'predecessor':{'path':str(source),'sha256':digest(raw)},'templates':refs,'actual_prepare_materialize_or_gate_performed':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'collector':collector,'writer':writer,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
