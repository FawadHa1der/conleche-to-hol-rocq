"""Finite source checkpoint. Does not run consumers, capture payloads or grant admission."""
import ast,datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=Path(__file__).parent;D=E/'persistent-string-promotion-boundary-selection-v10-draft'
roots={
 'collector':('persistent-string-promotion-final-absence-root-source-review-v7.json','884ee5e3fa2e814905e6a311bf7737c69e52049b74da6772ab8ce02cfaa1fd68'),
 'downstream':('persistent-string-promotion-v13-downstream-summary-root-source-review-v1.json','dd69f95b56be15e392b32f1a22ffb97e26a3a5ffb9b7b7479ae94e1aacd18676'),
 'planner':('persistent-string-promotion-v13-selection-planner-root-source-review-v1.json','7a548d1558fcefeafa99c9b2d2a99bee2b252319628468ae2d7ccfec1f53aaca'),
 'core_metadata':('persistent-string-promotion-v13-post-acceptance-root-source-review-v1.json','4c126a030566baa886566853ce6fc37e9c4f909102e4bd04f4c8abf2934d03e8')
}
packets=[
 'persistent-string-promotion-final-absence-source-v7',
 'persistent-string-promotion-final-absence-v7-independent-hol-peer-v1',
 'persistent-string-promotion-final-absence-root-source-v7',
 'persistent-string-promotion-v13-downstream-summary-integration-source-v1',
 'persistent-string-promotion-v13-downstream-summary-integration-independent-v1',
 'persistent-string-promotion-v13-downstream-summary-root-v1',
 'persistent-string-promotion-v13-post-acceptance-integration-contract-v1',
 'persistent-string-promotion-v13-post-acceptance-source-v1',
 'persistent-string-promotion-v13-post-acceptance-integration-independent-v1',
 'persistent-string-promotion-v13-post-current-base-fragment-v1',
 'persistent-string-promotion-v13-core-metadata-consumer-fixtures-v1',
 'persistent-string-promotion-v13-post-acceptance-root-v1',
 'persistent-string-promotion-v13-root-path-proposal-v1',
 'persistent-string-promotion-boundary-selection-v10-draft/assembler-source-v1',
 'persistent-string-promotion-boundary-selection-v10-draft/assembler-independent-v1',
 'persistent-string-promotion-boundary-selection-v10-draft/assembler-root-v1',
 'persistent-string-promotion-boundary-selection-v10-draft/role-static-contract-v1'
]
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and not p.is_symlink()and p.is_file()
 assert not any(x in ('__pycache__','.git')for x in p.parts)
 b=p.read_bytes();assert len(b)<=32*2**20,(p,len(b))
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def write(p,d):
 with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
for label,(name,h)in roots.items():
 d=doc(C/name,h);assert d['issuer']=='root'and d['source_review_passed']is True and d['blocking_findings']==[]
 assert d['proof_acceptance']is d['full_port_complete']is False
 for p,sha in d['checked_files'].items():read(p,sha)
for directory in packets:
 p=E/directory;assert p.is_dir()
 for leaf in sorted(p.rglob('*')):
  assert not leaf.is_symlink(),leaf
  if leaf.is_file():read(leaf)
for p in sorted(D.iterdir()):
 if p.is_file():read(p)
selected=[
 (D/'assembler-source-v1/planner.draft03.py','ec1c0319b1aae65a35e3ceec885f41b9029b7db0fe7a5ef22247b96f13afc917'),
 (E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py','3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'),
 (E/'persistent-string-promotion-v13-post-acceptance-source-v1/build.py','2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1'),
 (E/'persistent-string-promotion-v13-post-acceptance-source-v1/metadata_summary.py','784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d'),
 (E/'persistent-string-promotion-v13-post-current-base-fragment-v1/current_base.py','e55c532da9da153825248d02c80478427d6ef4925880c66855af93b093652d96')
]
for p,h in selected:ast.parse(read(p,h))
role=doc(D/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')
assert role['runtime_admission']is False and role['contract_nested_descriptors_do_not_expand_initial_selection']is True
read(Path(__file__))
inventory=write(O/'inventory.json',{'schema':'promotion_v13_held_adapter_source_checkpoint_inventory_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'source_and_metadata_only':True,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'promotion_v13_held_adapters_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,'source_clearances':{label:{'path':str(C/name),'sha256':h}for label,(name,h)in roots.items()},'selected_role_contract':{'path':str(D/'role-static-contract-v1/contract-v2.json'),'sha256':checked[str(D/'role-static-contract-v1/contract-v2.json')]},'source_metadata_files_rehashed':len(checked),'source_metadata_bytes_rehashed':sum(sizes.values()),'selected_implementation_ASTs_parsed':len(selected),'source_only_checkpoint':True,'earlier_failed_drafts_and_real_tool_returns_retained':True,'planner_root_is_source_author_independent_review_is_separate':True,'concrete_selection_derived':False,'complete_final_phase_budget_admitted':False,'actual_capture_or_scan_started':False,'new_compiler_or_kernel_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
checkpoint=write(C/'persistent-string-promotion-v13-held-adapters-root-checkpoint-v1.json',record)
allow=sorted({str(Path(p).relative_to(R))for p in checked}|{str(Path(inventory['path']).relative_to(R)),str(Path(checkpoint['path']).relative_to(R))})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(allow)+'\n')
print(json.dumps({'checkpoint':checkpoint,'inventory':inventory,'source_metadata_files':len(checked),'source_metadata_bytes':sum(sizes.values()),'finite_commit_paths':len(allow),'full_port_complete':False},sort_keys=True))
