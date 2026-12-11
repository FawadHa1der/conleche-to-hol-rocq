"""Additive source generation only. Never import or execute the collector."""
import ast,difflib,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
OLD=E/'persistent-string-promotion-final-absence-source-v4';HERE=E/'persistent-string-promotion-final-absence-source-v5'
OLD_SHA='cecf77a5c19514a657fbd269d818f19d56fd7393510bebd78595c3dc68541b20'
CHANGES={
 'SELF':"E/'persistent-string-promotion-final-absence-source-v5/collector.py'",
 'OUT':"E/'persistent-string-promotion-final-absence-v6'",
 'ACTIVATION':"C/'persistent-string-promotion-final-absence-root-disposition-v6.json'",
 'ROOT_REVIEW':"C/'persistent-string-promotion-final-absence-root-source-review-v5.json'",
 'PREPARED':"E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'",
 'HISTORY':"E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json'"}
LITERALS={"value['post_disposition_sessions'],[35992,46479,72360,87689]":"value['post_disposition_sessions'],[35992,46479,64642,72360,73700,87689]",'len(leaders)==351':'len(leaders)==467','len(pids)==33':'len(pids)==42'}
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def save(path,raw):
    with path.open('xb')as f:f.write(raw)
    return {'path':str(path),'sha256':digest(raw)}
def record(path,value):return save(path,encode(value))
def key(node):return ast.dump(node,include_attributes=False)
def assignment(node):return node.targets[0].id if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)else None
def rewrite(source):
    raw=source;lines=raw.splitlines(keepends=True);offsets=[0]
    for line in lines:offsets.append(offsets[-1]+len(line))
    edits=[];seen=[]
    for node in ast.parse(raw).body:
        name=assignment(node)
        if name in CHANGES:
            seen.append(name);edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,(name+'='+CHANGES[name]).encode()))
    assert sorted(seen)==sorted(CHANGES)
    for a,b,value in sorted(edits,reverse=True):raw=raw[:a]+value+raw[b:]
    for old,new in LITERALS.items():assert raw.count(old.encode())==1;raw=raw.replace(old.encode(),new.encode())
    a=ast.parse(source);b=ast.parse(raw)
    functions=lambda t:{n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    fa=functions(a);fb=functions(b);assert fa.keys()==fb.keys()
    changed=[n for n in fa if key(fa[n])!=key(fb[n])];assert changed==['validate_prepared']
    for name in fa:
        if name!='validate_prepared':assert ast.get_source_segment(source.decode(),fa[name])==ast.get_source_segment(raw.decode(),fb[name])
    prior=ast.get_source_segment(source.decode(),fa['validate_prepared']);new=ast.get_source_segment(raw.decode(),fb['validate_prepared'])
    for old,replacement in LITERALS.items():assert new.count(replacement)==1;new=new.replace(replacement,old)
    assert new==prior
    rest=lambda t:[key(n)for n in t.body if assignment(n)not in CHANGES and not(isinstance(n,ast.FunctionDef)and n.name=='validate_prepared')]
    assert rest(a)==rest(b)
    return raw,{'changed_assignments':CHANGES,'changed_function':'validate_prepared','exact_literal_changes':LITERALS,'unchanged_definitions':[n for n in fa if n!='validate_prepared'],'other_module_AST_identical':True,'unchanged_definitions_byte_identical':True,'validate_prepared_inverse_substitution_byte_identical':True}
def substitute(value,mapping):
    if type(value)is str:return mapping.get(value,value)
    if type(value)is list:return [substitute(v,mapping)for v in value]
    if type(value)is dict:return {k:substitute(v,mapping)for k,v in value.items()}
    return value
def main():
    raw=(OLD/'collector.py').read_bytes();assert digest(raw)==OLD_SHA
    out,conservation=rewrite(raw);source=save(HERE/'collector.py',out)
    mapping={str(OLD/'collector.py'):source['path'],OLD_SHA:source['sha256'],str(C/'persistent-string-promotion-final-absence-root-disposition-v5.json'):str(C/'persistent-string-promotion-final-absence-root-disposition-v6.json'),str(C/'persistent-string-promotion-final-absence-root-source-review-v4.json'):str(C/'persistent-string-promotion-final-absence-root-source-review-v5.json'),str(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json'):str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),str(E/'persistent-string-promotion-final-absence-root-launch-v5/tool-terminal-collection.json'):str(E/'persistent-string-promotion-final-absence-root-launch-v6/tool-terminal-collection.json'),str(E/'persistent-string-promotion-final-absence-v5/outcome.json'):str(E/'persistent-string-promotion-final-absence-v6/outcome.json')}
    oldpins={'command-template.json':'735fec1aaa29ec4b9671650577a9151a67652931c3706b7f127239c1966fd8bb','root-disposition-template.json':'c0b1c98bf57ef54db510aebe8a9ce8c2df2be63ed797a9c65ef92883cb8e88f8','terminal-collection-contract.json':'34a86634b13d699cb95fc27b34e5105f3e63f910794550e5857fe9fc3b3cdd48'}
    templates={}
    for name,pin in oldpins.items():
        before=(OLD/name).read_bytes();assert digest(before)==pin
        templates[name]=record(HERE/name,substitute(json.loads(before),mapping))
    record(HERE/'conservation.json',conservation)
    save(HERE/'collector-delta.diff',''.join(difflib.unified_diff(raw.decode().splitlines(True),out.decode().splitlines(True),fromfile=str(OLD/'collector.py'),tofile=source['path'])).encode())
    result={'schema':'persistent_string_promotion_final_absence_source_generation_v5','source':source,'predecessor':{'path':str(OLD/'collector.py'),'sha256':OLD_SHA},'templates':templates,'six_positive_sessions':[35992,46479,64642,72360,73700,87689],'full_history_jobs':7,'genuine_null_session_preserved_by_preparation':True,'leader_count':467,'control_pid_count':42,'actual_prepared_history_sha256':None,'actual_preparation_or_scan_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    record(HERE/'source-generation.json',result);print(json.dumps(result,sort_keys=True))
if __name__=='__main__':main()
