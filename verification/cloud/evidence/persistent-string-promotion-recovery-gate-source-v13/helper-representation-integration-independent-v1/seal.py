"""Seal helper component clearance; final combined/provider clearance remains separate."""
import datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';H=Path(__file__).parent;checked={}
def raw(p,want=None):
 p=Path(p);assert p.is_relative_to(C)and p.suffix in ('.py','.json','.md','.txt','.v');before=p.lstat();assert stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert want is None or want==d;checked[str(p)]=d;return b
def doc(p,want=None):return json.loads(raw(p,want))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def put(p,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 checked[str(p)]=hashlib.sha256(b).hexdigest();return ref(p)
details=doc(H/'concrete-review-details.json','9552ca5cf56a1004ee50431268d3ce96c3f3b7d60f45a06f540290a2d247fe02')
assert details['component_source_review_passed']is True and details['blocking_findings']==[] and details['checks_passed']==32 and details['prior_independent_pure_fixture_checks']==49
for p,h in details['checked_files'].items():raw(p,h)
for p in sorted(H.iterdir()):assert p.is_file();raw(p)
stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest=put(H/'manifest.json',{'schema':'promotion_v13_helper_integration_independent_component_manifest_v1','recorded_utc':stamp,'source':details['source'],'source_manifest':details['source_manifest'],'source_freeze':details['source_freeze'],'checked_files':dict(checked),'scope_details':ref(H/'concrete-review-details.json'),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=put(H/'freeze.json',{'schema':'promotion_v13_helper_integration_independent_component_freeze_v1','recorded_utc':stamp,'manifest':manifest,'source':details['source'],'independent_concrete_checks':32,'independent_pure_fixture_checks':49,'combined_dispatch_reviewed':False,'provider_implementation_clearance_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
review=put(H/'review.json',{'schema':'promotion_v13_helper_representation_integration_independent_source_review_v1','reviewer':'v11_history_boundary_peer','recorded_utc':stamp,'source_review_passed':True,'blocking_findings':[],'source':details['source'],'source_manifest':details['source_manifest'],'source_freeze':details['source_freeze'],'provider_sources':details['provider_sources'],'independent_manifest':manifest,'independent_freeze':freeze,'scope_details':ref(H/'concrete-review-details.json'),'checked_files':dict(checked),'independent_concrete_checks':32,'independent_pure_fixture_checks':49,'author_concrete_checks_inspected':17,'physical_Inputs_unchanged':True,'existing_module_frame_unchanged':True,'exact_seven_G7_scopes':True,'guard992_and_fixed_post_logical_map_preserved':True,'helper_identity_assertion_sites':2,'helper_finish_phase_call_sites':1,'helper_direct_summary_call_sites':0,'same_Inputs_failed_factory_retry_refused':True,'combined_guard_outer_plan_reviewed':False,'provider_implementation_independent_clearance_claimed':False,'runtime_payload_or_proof_operation_performed':False,'scope':'Helper component source clearance only. Concrete e9c734 exactly derives from frozen101d using generator85736 and selected provider/policy/verifier descriptors. Seven changed definitions and two additions; all52 other definitions/Inputs/current physical reads remain unchanged.49 tiny fictional tests and32 concrete/source checks passed. Provider implementation, combined guard/outer/plan and actual boundary/allocation/admission remain separate requirements. No real provider factory/archive/proof/scan executed.','execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':review,'manifest':manifest,'freeze':freeze,'details':ref(H/'concrete-review-details.json'),'checked_files':len(checked),'component_source_review_passed':True,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
