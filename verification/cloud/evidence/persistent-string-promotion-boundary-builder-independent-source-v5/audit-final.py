"""Narrow final materializer source audit. No preparation or actual refs followed."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-builder-source-v5'
P=E/'persistent-string-promotion-boundary-builder-independent-source-v5'
checked={};cases=[]
def read(path,sha):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha,str(path)
 checked[str(path)]=sha;return raw
def check(name,value):assert value,name;cases.append(name)
draft=read(H/'materialize_boundary.draft.py','c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f')
final=read(H/'materialize_boundary.py','43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037')
root_path=C/'persistent-string-promotion-recovery-root-source-review-v10.json'
peer_path=C/'persistent-string-promotion-recovery-independent-source-review-v10.json'
root_sha='6b2d66761dccf5d2a4ed408e90bf4e306ad2d22618c76d7f5fe9230c7de82f23'
peer_sha='df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561'
root=json.loads(read(root_path,root_sha));peer=json.loads(read(peer_path,peer_sha))
old,new=ast.parse(draft),ast.parse(final)
def assignment(tree):
 nodes=[n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES']
 assert len(nodes)==1;return nodes[0]
a,b=assignment(old),assignment(new);old_sources,new_sources=ast.literal_eval(a.value),ast.literal_eval(b.value)
check('same exact source descriptor keys',old_sources.keys()==new_sources.keys())
check('only two reviewed descriptor values differ',[k for k in old_sources if old_sources[k]!=new_sources[k]]==['source_root','source_peer'])
check('draft keeps null review hashes',old_sources['source_root']==(str(root_path),None)and old_sources['source_peer']==(str(peer_path),None))
check('final refs equal exact root and peer clearances',new_sources['source_root']==(str(root_path),root_sha)and new_sources['source_peer']==(str(peer_path),peer_sha))
def outside(raw,n):
 lines=raw.splitlines(keepends=True);return b''.join(lines[:n.lineno-1]),b''.join(lines[n.end_lineno:])
check('every byte outside SOURCES assignment identical',outside(draft,a)==outside(final,b))
def without(tree):return [ast.dump(n,include_attributes=False)for n in tree.body if n is not assignment(tree)]
check('all other module AST identical',without(old)==without(new))
old_defs={n.name:ast.dump(n,include_attributes=False)for n in old.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
new_defs={n.name:ast.dump(n,include_attributes=False)for n in new.body if isinstance(n,(ast.ClassDef,ast.FunctionDef))}
check('every function and class identical',old_defs==new_defs)
check('exact10-field nonauthorizing V10 root source review',set(root)==set('schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split())and root['schema']=='persistent_string_promotion_recovery_root_source_review_v10'and root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and all(root[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
check('root binds exact V10 independent clearance',root['independent_source_review']=={'path':str(peer_path),'sha256':peer_sha}and peer['source_review_passed']is True and peer['blocking_findings']==[]and all(peer[k]is False for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete')))
check('root reviewed exact predecessor draft',root['checked_files'].get(str(H/'materialize_boundary.draft.py'))==hashlib.sha256(draft).hexdigest())
check('root and peer reviewed unchanged plan/guard/outer/helper/migration',all(root['checked_files'].get(new_sources[k][0])==new_sources[k][1]and peer['checked_files'].get(new_sources[k][0])==new_sources[k][1]for k in ('plan','guard','outer','helper','source_migration')))
result={'schema':'persistent_string_promotion_v5_final_source_independent_delta_check_v1','checked_files':checked,'checks':cases,'passed':len(cases),'identical_function_class_definitions':len(old_defs),
 'runtime_metadata_maps_followed':False,'actual_inputs_opened':False,'actual_prepare_or_materialize_called':False,
 'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with (P/'results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'passed':len(cases),'identical_function_class_definitions':len(old_defs),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
