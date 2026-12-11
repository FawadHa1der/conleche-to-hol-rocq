"""Seal finite combined V11 source review. No compiled/runtime payload maps."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v11';O=Path(__file__).parent;P=H/'draft02-independent-review-v1';checked={};sizes={}
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_absolute()and p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1
 b=p.read_bytes();a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'))
 d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(str(p),d,h);assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def put(p,d):
 b=(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 checked[str(p)]=hashlib.sha256(b).hexdigest();sizes[str(p)]=len(b);return ref(p)
manifest=doc(H/'manifest.json','e366db68882884f182995363305de56d8ce38ac3a58d0f6ca14ac5a8a9c52c22')
freeze=doc(H/'freeze.json','4594610a523f0ecda160a5d08c31181dc1187e73e69ce44df4df965e4eba228c')
assert len(manifest['checked_files'])==111
for p,h in manifest['checked_files'].items():assert len(read(p,h))==manifest['file_sizes'][p]
assert sum(manifest['file_sizes'].values())==3683118
candidate=doc(C/'persistent-string-promotion-recovery-source-candidate-v11.json','36e84a53340f7114301f863fc7c2aef9f059118d4bdf44ea378252b74c7309fc')
plan=doc(C/'persistent-string-promotion-launcher-candidate-v11.json','5dc538339ccb3f91b84a94fb17ddae280ca55b84555ed380a1988944ac71176e')
assert len(plan['source_inputs'])==770
for p,h in plan['source_inputs'].items():
 path=Path(p);assert path.suffix in ('.v','.py','.json','.md','.txt')
 assert path.is_relative_to(C)or path.is_relative_to(R/'rocq')or path in [Path('/workspace/.proof-native/linux-generated')/n for n in ('AguaCheckerSourceData.v','AguaCheckerSourcePart040.v','AguaCheckerSourcePart041.v')]
 read(p,h)
source_bytes=sum(sizes[p]for p in plan['source_inputs'])
component=doc(P/'component-summary.json','245ecca9a159fdc765d5eaa23b0de49885da209cde2a895629f49d7b91229bcd')
assert component['component_source_review_passed']is True and component['independent_checks_passed']==105 and component['blocking_findings_for_component_scope']==[]
for p,h in component['checked_files'].items():read(p,h)
doc(P/'component-peer-manifest.json','13c203c4034f3e2048d5e64dbeb7dcf60c050addc19b2097130d01cc71a3cc38')
doc(P/'component-peer-freeze.json','23129b44823fbae0ac9e3b5b4113e4200ff279e20f8c738226ac27755b09d8f1')
read(P/'component-freeze-tool-collection.json')
dispatch=doc(O/'dispatch-review.json','0112e957abd0dd4d58a9f0f2487e0f698de1b48421819886f144b58c8565aaac')
mat=doc(O/'materializer-template-review.json','a4c1ad34a3b53b991f28aaa5dfade6420f62671a77dbeefc5b3905c34b02c663')
assert dispatch['guard_outer_plan_review_passed']is True and dispatch['checks_passed']==34 and mat['inert_draft_review_passed']is True and mat['checks_passed']==21
for d in (dispatch,mat):
 assert d['blocking_findings']==[]and d['execution_authorization']is d['proof_acceptance']is d['full_port_complete']is False
 for p,h in d['checked_files'].items():read(p,h)
for name in ('dispatch-tool-collection.json','review-materializer.py','materializer-attempt01-tool-collection.json','materializer-attempt02-tool-collection.json','seal-combined-review.py'):read(O/name)
read(H/'freeze-tool-return.json')
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
details=put(O/'combined-review-details.json',{'schema':'promotion_v11_independent_combined_source_details_v1','reviewer':'gen5_actual_peer_resume','recorded_utc':stamp,'source_review_passed':True,'blocking_findings':[],'independent_checks_passed':160,'check_breakdown':{'component_routing_and_controls':80,'component_freeze_and_terminal':25,'guard_outer_plan':34,'materializer_draft_and_template':21},'reports':[ref(P/'component-summary.json'),ref(O/'dispatch-review.json'),ref(O/'materializer-template-review.json')],'author_frozen_source_files_checked':111,'author_frozen_source_bytes_checked':3683118,'declared_source_metadata_inputs_physically_hashed':770,'declared_source_metadata_bytes_hashed':source_bytes,'current694_source_hashes_match_V6':True,'source_input_scope':'696 Rocq sources including two retained historical before-copies;19Python,52JSON,1Markdown,2text. Exactly three declared generated .v files outside repository. No compiled objects, interpreter executable, whole archives or runtime payload maps were read by combined source seal.','resolved_findings':['Dual bound-only and snapshot reader interfaces retained for static promotion checks.','Exact recorded73700 five-control and64642 four-control closures are mandatory, joined to pinned raw ancestry and receipt parent identities.'],'preserved_review_failures':['967029: naive substring ordering check matched preceding session classification; exact dispatch branch check corrected additively.','e053ed: review helper interpreted materializer manifest row objects as digest strings; corrected SHA/size row handling in additive v2.'],'materializer_finalization_contract':'Inert draft2c476 contains exactly two unresolved review digests and rejects before Memory. Future root finalizer62e056 requires this peer and matching root review bind draft+plan+guard+outer+helper+migration; only two SOURCES SHA literals may change. No final materializer source exists or is accepted by this review.','per_poll_clock_chronology_claimed':False,'current_process_absence_or_resource_measurement_performed':False,'actual_boundary_prepared':False,'actual_gate_issued':False,'compiler_or_kernel_executed':False,'original_runtime_or_compiled_payload_maps_dereferenced':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
peer_manifest=put(O/'manifest.json',{'schema':'promotion_v11_independent_combined_source_manifest_v1','checked_files':dict(checked),'details':details,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
peer_freeze=put(O/'freeze.json',{'schema':'promotion_v11_independent_combined_source_freeze_v1','manifest':peer_manifest,'details':details,'source_review_passed':True,'independent_checks_passed':160,'materializer_is_inert_two_review_pin_draft':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
review={'schema':'persistent_string_promotion_recovery_independent_source_review_v11','reviewer':'gen5_actual_peer_resume','recorded_utc':stamp,'source_review_passed':True,'blocking_findings':[],'checked_files':dict(checked),'source_candidate':ref(C/'persistent-string-promotion-recovery-source-candidate-v11.json'),'source_manifest':ref(H/'manifest.json'),'source_freeze':ref(H/'freeze.json'),'details':details,'independent_manifest':peer_manifest,'independent_freeze':peer_freeze,'independent_checks_passed':160,'current694_source_hashes_match_V6':True,'original_V10_migration_definitions_unchanged':True,'failed_V4_V5_generations_usable_as_origins':False,'materializer_draft_source_review_passed':True,'materializer_finalized_source_review_passed':False,'fresh_boundary_absence_gate_and_actual_proof_still_required':True,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
out=put(C/'persistent-string-promotion-recovery-independent-source-review-v11.json',review)
print(json.dumps({'review':out,'manifest':peer_manifest,'freeze':peer_freeze,'details':details,'independent_checks':160,'checked_files':len(review['checked_files']),'source_inputs_hashed':770,'source_input_bytes':source_bytes,'actual_runtime_or_proof_executed':False,'full_port_complete':False},sort_keys=True))
