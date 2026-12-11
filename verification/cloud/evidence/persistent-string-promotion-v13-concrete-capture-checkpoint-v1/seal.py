"""Preserve reviewed concrete capture, binding and advisory budget evidence."""
import datetime,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)or(str(p)in EXTERNAL and h==EXTERNAL[str(p)])
 assert p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=32*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or h==sha,(str(p),h,sha)
 assert str(p)not in checked or checked[str(p)]==sha
 checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,value):
 with p.open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
 return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
config=doc(O/'inputs.json');records=[]
for p,h,field in config['records']:
 j=doc(p,h);assert j[field]is True and j.get('blocking_findings',[])==[]
 assert j['proof_acceptance']is j['full_port_complete']is False;records.append(j)
 for q,sha in j.get('checked_files',{}).items():read(q,sha)
for p,h in config['manifests']:
 for q,sha in doc(p,h)['files'].items():read(q,sha)
for p in config['lists']:
 for line in read(p).decode().splitlines():
  q=R/line;assert str(q.relative_to(R))==line;read(q)
for directory in config['directories']:
 for p in sorted(Path(directory).iterdir()):assert p.is_file()and not p.is_symlink();read(p)
for p in config['additional_files']:read(p)
read(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f')
read(D/'history-selection.json','43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc')
forecast=records[8];observation=records[3]
assert forecast['history_prediction_bytes']==142293
assert forecast['conditional_preparation_result_bytes_lower']==forecast['conditional_preparation_result_bytes_upper']==3243304
assert observation['five_capture_metadata_bytes_for_observed_widths']==54428540
assert 1947615720-1879111469-54428540-3124899-142293-3243304==forecast['remaining_necessary_provider_allowance_before_all_other_U_K_R']==7565215
for k in ['final_phase_budget_admitted','all_other_U_K_R_counted','provider_prepare_or_actual_consumer_called','modeled_operational_artifacts_written']:assert forecast[k]is False
read(Path(__file__))
inventory=save(O/'inventory.json',{'schema':'promotion_v13_concrete_capture_checkpoint_inventory_v1','files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'total_bytes':sum(sizes.values()),'external_historical_metadata_allowlist':EXTERNAL,'source_and_metadata_only':True,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'promotion_v13_concrete_capture_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'inventory':inventory,'review_records':[ref(p)for p,h,f in config['records']],
 'source_metadata_files_rehashed':len(checked),'source_metadata_bytes_rehashed':sum(sizes.values()),'binding':ref(D/'boundary-bindings.draft.json'),'history_companion':ref(D/'history-selection.json'),
 'selected_history_jobs':13,'selected_history_leaders':704,'selected_history_controls':68,'binding_independent_source_checks':485,'binding_generated_bytes_independent_checks':129,
 'capture_wrapper_independent_checks':397,'capture_actual_source_rederivation_independent_checks':321,'capture_root_rederived_files':6,'capture_runtime_source_map_files':10,
 'capsule_selected_draft':'05','capsule_independent_checks':443,'capsule_late_loop_checks':15,'template_fixed_pins':2,'template_late_null_pins':9,
 'initial_input_count':15714,'initial_input_stat_bytes':1879111469,'observed_leaf_width_vectors':15714,'observed_ancestor_width_vectors':1554,'five_capture_metadata_shape_bytes':54428540,
 'history_source_prediction_bytes':142293,'conditional_preparation_source_shape_bytes':3243304,'conditional_remaining_before_all_other_U_K_R':7565215,
 'conditional_budget_scope':'Current observed identity widths and successful preparation shape only. Every remaining mandatory U control plus K/R and external buffer allocation remains to be counted. No future identity or physical fit is accepted.',
 'generated_binding_and_six_capture_sources_preserved':True,'concrete_capture_source_cleared':True,'offline_provenance_separate_from_explicit_runtime_source_map':True,'mandatory_runtime_binding_and_companion_retained_as_later_U_obligations':True,
 'initial_root_check_tool_envelope_failure_preserved':True,'operational_history_issued':False,'actual_capture_or_absence_scan_started':False,'all_later_controls_selected':False,'complete_final_phase_budget_admitted':False,
 'new_compiler_or_kernel_acceptance':False,'proof_acceptance':False,'full_port_complete':False}
checkpoint=save(C/'persistent-string-promotion-v13-concrete-capture-root-checkpoint-v1.json',record)
paths=sorted({str(Path(p).relative_to(R))for p in checked if Path(p).is_relative_to(R)}|{str(Path(x['path']).relative_to(R))for x in [inventory,checkpoint]})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
print(json.dumps({'checkpoint':checkpoint,'source_metadata_files':len(checked),'source_metadata_bytes':sum(sizes.values()),'finite_commit_paths':len(paths),'full_port_complete':False},sort_keys=True))
