"""Fill only the two reviewed V10 source-authority refs in the immutable draft.

This reads source-clearance metadata only; it never prepares a boundary or
follows runtime/actual anchors. All source records remain non-authorizing.
"""
import argparse,ast,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v5'
p=argparse.ArgumentParser();p.add_argument('--root-review-sha256',required=True);p.add_argument('--peer-review-sha256',required=True);a=p.parse_args()
def read(path,sha):
 b=path.read_bytes();assert hashlib.sha256(b).hexdigest()==sha,str(path);return b
def write(path,value):
 b=value if isinstance(value,bytes)else (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with path.open('xb')as f:f.write(b)
 return {'path':str(path),'sha256':hashlib.sha256(b).hexdigest()}
assert re.fullmatch('[0-9a-f]{64}',a.root_review_sha256)and re.fullmatch('[0-9a-f]{64}',a.peer_review_sha256)
draft_path=H/'materialize_boundary.draft.py';draft=read(draft_path,'c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f').decode()
root_path=C/'persistent-string-promotion-recovery-root-source-review-v10.json';peer_path=C/'persistent-string-promotion-recovery-independent-source-review-v10.json'
root=json.loads(read(root_path,a.root_review_sha256));peer=json.loads(read(peer_path,a.peer_review_sha256))
fields=set('schema issuer recorded_utc source_review_passed blocking_findings checked_files independent_source_review execution_authorization proof_acceptance full_port_complete'.split())
assert type(root)is dict and set(root)==fields and root['schema']=='persistent_string_promotion_recovery_root_source_review_v10' and root['issuer']=='root'
assert root['source_review_passed']is True and root['blocking_findings']==[] and root['independent_source_review']=={'path':str(peer_path),'sha256':a.peer_review_sha256}
for key in ('execution_authorization','proof_acceptance','full_port_complete'):assert root[key]is False
assert peer['source_review_passed']is True and peer['blocking_findings']==[] and peer['proof_acceptance']is False and peer['full_port_complete']is False
tree=ast.parse(draft);nodes=[n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES'];assert len(nodes)==1;node=nodes[0]
sources=ast.literal_eval(node.value);assert sources['source_root']==(str(root_path),None)and sources['source_peer']==(str(peer_path),None)
for k in ('plan','outer','guard'):
 name,sha=sources[k];assert root['checked_files'].get(name)==sha
assert root['checked_files'].get(str(peer_path))==a.peer_review_sha256
sources['source_root']=(str(root_path),a.root_review_sha256);sources['source_peer']=(str(peer_path),a.peer_review_sha256)
lines=draft.splitlines(keepends=True);final=''.join(lines[:node.lineno-1])+'SOURCES = '+repr(sources)+'\n'+''.join(lines[node.end_lineno:])
newtree=ast.parse(final)
def without_sources(t):return [ast.dump(n,include_attributes=False)for n in t.body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='SOURCES')]
assert without_sources(tree)==without_sources(newtree)
old_sources=ast.literal_eval(node.value);assert [k for k in old_sources if old_sources[k]!=sources[k]]==['source_root','source_peer']
ref=write(H/'materialize_boundary.py',final.encode())
write(H/'finalization.json',{'schema':'persistent_string_promotion_v5_materializer_source_finalization_v1','source':ref,
 'predecessor_draft':{'path':str(draft_path),'sha256':'c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f'},
 'source_root':{'path':str(root_path),'sha256':a.root_review_sha256},'source_peer':{'path':str(peer_path),'sha256':a.peer_review_sha256},
 'only_changed_source_refs':['source_root','source_peer'],'all_function_class_and_other_module_AST_unchanged':True,
 'actual_inputs_opened':False,'actual_prepare_or_materialize_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'source':ref,'only_two_source_clearance_refs_filled':True,'actual_prepare_or_materialize_called':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
