"""Seal checkpoint evidence without rescanning committed content or active work."""
import hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
O=E/'persistent-string-promotion-v14-source-checkpoint-inventory-v1';P=O/'independent-v1'
def raw(p):
 p=Path(p);assert p.is_absolute()and p.is_relative_to(E)and p.suffix in {'.json','.py','.md','.txt'}
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024*1024
 with p.open('rb')as f:b=f.read(16*1024*1024+1)
 assert len(b)==s.st_size<=16*1024*1024
 return b
def pin(p):
 b=raw(p);return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def doc(p):return json.loads(raw(p))
def put(p,d):
 with p.open('x')as f:f.write(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n')
assert pin(O/'inventory.json')=={'sha256':'98321edb8d62c380f0ff0cbd1bd33a9e754cdc650246e4605e3c174ccf6c743c','bytes':83107}
assert pin(O/'root-comparison.json')=={'sha256':'025a66d8dda18993fdc11980c5b78d969a5ddac03af2a2cced0975ff27e1afcb','bytes':1042}
inventory=doc(O/'inventory.json');comparison=doc(O/'root-comparison.json')
assert inventory['checkpoint_inventory_passed']is True and inventory['blocking_findings']==[]
assert inventory['selected_file_count']==126 and inventory['selected_file_bytes']==2731193
assert inventory['missing_selected_or_support_files']==[] and inventory['overlapping_selected_paths']==[]
assert comparison['exact_path_sha256_byte_map_equal']is True
rootref=comparison['root_inventory'];assert pin(rootref['path'])=={'sha256':rootref['sha256'],'bytes':rootref['bytes']}
root=doc(rootref['path']);selected={p:{k:d[k]for k in ['sha256','bytes']}for p,d in inventory['selected_files'].items()}
assert selected==root['checked_files'] and set(selected)==set(root['selected_commit_files'])
assert raw(O/'checkpoint-content-allowlist.txt').decode().splitlines()==sorted(selected)
assert doc(O/'inventory-tool-return.json')['chunk_id']=='d156ea'and doc(O/'inventory-tool-return.json')['exit_code']==0
assert doc(O/'root-comparison-tool-return.json')['chunk_id']=='8a662f'and doc(O/'root-comparison-tool-return.json')['exit_code']==0
for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:assert inventory[k]is False
selection=doc(O/'independent-selection.json');assert set(selection)=={'review','manifest','freeze'}
for role,d in selection.items():
 assert set(d)=={'path','sha256'}and d['path']==str(P/(role+'.json'))and pin(d['path'])['sha256']==d['sha256']
peer_manifest=doc(P/'manifest.json')
peer_review=doc(P/'review.json')
assert peer_review['source_review_passed']is True and peer_review['checkpoint_map_review_passed']is True and peer_review['blocking_findings']==[]
assert peer_review['parent_inventory']=={'path':str(O/'inventory.json'),**pin(O/'inventory.json')}
assert peer_review['selected_file_count']==126 and peer_review['selected_file_bytes']==2731193
assert peer_review['shallow_support_file_count']==28 and peer_review['shallow_support_file_bytes']==7827928
for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:assert peer_review[k]is False
peer_paths=raw(P/'commit-allowlist.txt').decode().splitlines()
assert peer_paths and len(peer_paths)==len(set(peer_paths))and all((R/p).parent==P for p in peer_paths)
assert set(peer_paths)==set(peer_manifest['own_added_file_allowlist'])
for p,d in peer_manifest['analysis_files'].items():assert pin(p)==d,p
own=['inventory.py','inventory.json','checkpoint-content-allowlist.txt','inventory-tool-return.json',
     'root-comparison.json','root-comparison-tool-return.json','README.md','seal.py','independent-selection.json',
     'commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json']
paths=sorted([str((O/n).relative_to(R))for n in own]+peer_paths)
assert len(paths)==len(set(paths))and not set(paths)&set(selected)
with (O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
excluded={'manifest.json','freeze.json','seal-tool-return.json'}
manifest={
 'schema':'promotion_v14_source_checkpoint_independent_inventory_manifest_v1',
 'selected_content_inventory':{'path':str(O/'inventory.json'),**pin(O/'inventory.json')},
 'root_exact126_comparison':{'path':str(O/'root-comparison.json'),**pin(O/'root-comparison.json')},
 'root_checkpoint_inventory':rootref,
 'own_analysis_files':{str(O/n):pin(O/n)for n in own if n not in excluded},
 'independent_finite_packet':{str(R/p):pin(R/p)for p in peer_paths},
 'own_added_file_allowlist':paths,
 'own_allowlist_is_separate_from_completed126_content':True,
 'git_commands_executed':False,'source_checkpoint_content_rehashed_by_this_seal':False,
 'scope':'Evidence for an independently authenticated source checkpoint and exact126 map comparison; no active MAT9/D12, root extra5 control review, Git or proof authority.',
 'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
put(O/'manifest.json',manifest)
put(O/'freeze.json',{
 'schema':'promotion_v14_source_checkpoint_independent_inventory_freeze_v1',
 'manifest':{'path':str(O/'manifest.json'),**pin(O/'manifest.json')},
 'selected_content_inventory':{'path':str(O/'inventory.json'),**pin(O/'inventory.json')},
 'independent_review':selection['review'],
 'git_commands_executed':False,'execution_authorization':False,'runtime_admission':False,
 'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'sealed':True,'own_allowlist_paths':len(paths),'manifest':pin(O/'manifest.json'),'freeze':pin(O/'freeze.json'),'own_allowlist':pin(O/'commit-allowlist.txt'),'git_commands_executed':False,'full_port_complete':False},sort_keys=True))
