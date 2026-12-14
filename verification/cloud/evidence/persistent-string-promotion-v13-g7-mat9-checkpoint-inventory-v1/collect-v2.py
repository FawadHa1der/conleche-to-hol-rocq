"""Enumerate only four frozen MAT9 own-file allowlists; no directory traversal."""
import hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
O=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
H=E/'persistent-string-promotion-v13-g7-mat9-peer-held-v1'
OUT=E/'persistent-string-promotion-v13-g7-mat9-checkpoint-inventory-v1'
PACKETS={
 'resolved_author':(O,'2993cafc5b7dae54ab019a734229ff3c8ad8b990f60f4d4dfe9c6235cc03cc98','f47e31883d1430ff01e9f71eb07925513fafc1f64a2bc08aa06f8140660690f6'),
 'resolved_independent':(O/'independent-v1','efd9a06b171fb713f6fc4e94cf363bef7b307d530b094d696e8ed7395e61edce','6af8b56427e82bfa56cb83564385aed9474996cad2347163e351f7059f4e3c1b'),
 'held_author':(H,'bec60d187763ef01c433e799bd7faa575814cd1f5cbfa16510014ac063eb83d1','abaf81ca395609f60d1b0b7dcbdd4bc28f262b2c8b59430f0338e12ae47e9581'),
 'held_independent':(H/'independent-v1','53d0f41426215ef9e677bc42a386c95da4bc96bf7241cd1790e5360d741d3379','6b675ecac43d999deaa01f665500cfbbe6dba86dfb36973e8c789c10c24a6b43')}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):
 with open(p,'rb')as f:b=f.read(16*2**20+1)
 assert len(b)<=16*2**20
 return b
rows={};packets={}
for name,(directory,fh,mh)in PACKETS.items():
 freeze_raw=read(directory/'freeze.json');assert sha(freeze_raw)==fh
 freeze=json.loads(freeze_raw);manifest=directory/'source-manifest.json';manifest_raw=read(manifest);assert sha(manifest_raw)==mh
 assert freeze['source_manifest']['path']==str(manifest)and freeze['source_manifest']['sha256']==mh
 if name in ('resolved_author','held_author'):
  names=freeze['own_packet_allowlist']
 else:
  manifest_doc=json.loads(manifest_raw)
  finite=manifest_doc['own_finite_files']
  assert type(finite)is list and all(type(n)is str and Path(n).name==n and n not in ('.','..')for n in finite)
  assert freeze['trailing_tool_return']=='seal-tool-return.json (outside self-hashing closure)'
  names=[str(directory/n)for n in finite+['source-manifest.json','freeze.json','seal-tool-return.json']]
 assert type(names)is list and len(names)==len(set(names))
 assert str(directory/'seal-tool-return.json')in names
 for value in names:
  p=Path(value);assert p.parent==directory and str(p)==value
  relative=str(p.relative_to(R));assert relative not in rows
  b=read(p);rows[relative]={'sha256':sha(b),'bytes':len(b),'packet':name}
 packets[name]={'freeze':{'path':str((directory/'freeze.json').relative_to(R)),'sha256':fh,'bytes':len(freeze_raw)},
 'source_manifest':{'path':str(manifest.relative_to(R)),'sha256':mh,'bytes':len(manifest_raw)},'selected_own_file_count':len(names)}
assert packets['resolved_author']['selected_own_file_count']==15 and packets['held_author']['selected_own_file_count']==11
report={'schema':'promotion_v13_g7_mat9_frozen_checkpoint_inventory_v1','source_only':True,'frozen_packet_count':4,'packets':packets,
 'selected_own_files':dict(sorted(rows.items())),'selected_own_file_count':len(rows),'selected_own_bytes':sum(v['bytes']for v in rows.values()),
 'active_canonical_issuance_audit_included':False,'recursive_directory_or_payload_scan_performed':False,'nested_audit_map_leaves_followed':False,
 'git_operation_performed':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
OUT.mkdir(parents=True,exist_ok=True);p=OUT/'allowlist.json';b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'allowlist':{'path':str(p),'sha256':sha(b),'bytes':len(b)},'selected_own_file_count':len(rows),'selected_own_bytes':report['selected_own_bytes'],'counts':{k:v['selected_own_file_count']for k,v in packets.items()},'full_port_complete':False},sort_keys=True))
