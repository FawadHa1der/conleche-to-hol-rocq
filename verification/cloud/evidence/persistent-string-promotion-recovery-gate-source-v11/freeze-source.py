"""Freeze explicit source/metadata selections. Never dereference plan runtime/source input maps."""
import ast,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';M=E/'persistent-string-promotion-boundary-builder-source-v6'
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_absolute()and p.is_relative_to(C)and p.resolve(strict=True)==p
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or h==d,(str(p),d,h)
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def seal(p,d):
 with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
component=doc(H/'draft02/component-manifest.json','0638f38c21791c9c5bd703bb66464b28b59e8dca4808ea6d669e426f95474b5d')
for p,v in component['files'].items():read(p,v['sha256'])
doc(H/'draft02/component-freeze.json','6d4a9ac4444966bbdb7c9a7178b28b7765553fa74c258f50b64519ce0dfbfc13')
read(H/'draft02/component-freeze-tool-return.json')
integration=doc(H/'integration01/manifest.json','2d173b4b01c285dbc2e177245a5deaf766c220f8fe05922af31d04736a8fc80f')
for p,h in integration['checked_files'].items():read(p,h)
doc(H/'integration01/freeze.json','55730364fc6bc62a0aeb81291ba7e68cdc3ba427a6a55d02f4cdfeefd572cc42');read(H/'integration01/freeze-tool-return.json')
materializer=doc(M/'manifest.json','02e22af6f867d9fd80b028cabab6070fb27388bf3fb2a899bf43c9aff4054f4c')
for p,v in materializer['checked_files'].items():read(p,v['sha256'])
doc(M/'freeze.json','3fbc9fe782d657a4a8a1918972ae644f84072e686c210bf2d7e6c089421bc45d');read(M/'freeze-tool-collection.json')
combined=doc(H/'combined-source-checks.json','1d1d17a204f3db6770f11c6a2e3f44c97d3d112e677f134df478bdd44408dd32');assert combined['check_count']==29
for n in ('verify-combined-source.py','combined-source-check-tool-return.json','CONTRACT.md','freeze-source.py'):read(H/n)
plan=doc(C/'persistent-string-promotion-launcher-candidate-v11.json','5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
for name in ('plan','guard','outer','helper','migration','guard_command_template'):
 value=integration[name];assert checked[value['path']]==value['sha256']
assert len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())
assert len(plan['source_inputs'])==770 and all(plan[k]is False for k in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
matref={'path':str(M/'materialize_boundary.draft.py'),'sha256':'2c476048b5e84120214aa21608492c830ac6825fdab7fee5c2eafd1c473033ac'};assert checked[matref['path']]==matref['sha256']
manifest=seal(H/'manifest.json',{'schema':'persistent_string_promotion_recovery_source_manifest_v11','checked_files':checked,'file_sizes':sizes,
 'scope':'Finite source, inert protocol and retained source/metadata/fictional test evidence. No actual boundary, runtime payload/archive/canonical proof-source rehash, current scan, gate or proof acceptance.',
 'plan_source_input_hashes_are_declarations':True,'current_canonical_source_bytes_rehashed_by_this_freeze':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=seal(H/'freeze.json',{'schema':'persistent_string_promotion_recovery_source_freeze_v11','manifest':manifest,
 **{key:integration[key]for key in ('plan','guard','outer','helper','guard_command_template')},'source_migration':integration['migration'],'materializer_draft':matref,
 'materializer_source_clearance_hashes_null':True,'author_component_fictional_checks':243,'author_component_finite_metadata_checks':6,
 'author_materializer_checks':56,'author_combined_source_checks':29,
 'independent_and_root_source_review_still_required':True,'actual_boundary_or_gate_created':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=seal(C/'persistent-string-promotion-recovery-source-candidate-v11.json',{'schema':'persistent_string_promotion_recovery_source_candidate_v11',
 'status':'frozen_source_pending_independent_and_root_clearance','manifest':manifest,'freeze':freeze,
 'source_contract':{'path':str(H/'CONTRACT.md'),'sha256':checked[str(H/'CONTRACT.md')]},
 **{key:integration[key]for key in ('plan','guard','outer','helper','guard_command_template')},'source_migration':integration['migration'],'materializer_draft':matref,
 'source_root_review_path':str(C/'persistent-string-promotion-recovery-root-source-review-v11.json'),
 'source_peer_review_path':str(C/'persistent-string-promotion-recovery-independent-source-review-v11.json'),
 'actual_anchors':None,'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'checked_source_files':len(checked),'checked_source_bytes':sum(sizes.values()),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
