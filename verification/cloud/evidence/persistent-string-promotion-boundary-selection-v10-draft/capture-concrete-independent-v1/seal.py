"""Seal the independent concrete-source review; no consumer invocation."""
import hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};sizes={};checks=[]
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def read(p,h=None):
 p=Path(p);ck('bounded ordinary metadata leaf '+str(p),p.is_file()and not p.is_symlink()and p.stat().st_size<=32*2**20)
 b=p.read_bytes();s=hashlib.sha256(b).hexdigest();ck('exact metadata SHA '+str(p),h is None or h==s)
 ck('consistent map join '+str(p),str(p)not in checked or checked[str(p)]==s);checked[str(p)]=s;sizes[str(p)]=len(b);return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return{'path':str(p),'sha256':checked[str(p)]}
def enc(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(p,v):
 b=enc(v)
 with p.open('xb')as f:f.write(b)
 return{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
ck('isolated bytecode-free seal',bool(sys.flags.isolated and sys.dont_write_bytecode))
ck('exact boundary note arguments',len(sys.argv)==3)
boundary_note=Path(sys.argv[1]);boundary_sha=sys.argv[2]
ck('finite explicit boundary note path',boundary_note.parent==D/'capture-concrete-boundary-reader-v1')
rederived=doc(O/'rederivation.json','3488300876e7e86d82e191c581ade0ff0ac8bc1edc7925cf37513ebdfbfc8ce5')
reader_path=D/'capture-concrete-reader-independent-v1/analysis.json'
reader=doc(reader_path,'5579781b277e3b261416c0109416922fe4f1c79bf3ffb82f7b8253172277f7fe')
boundary=doc(boundary_note,boundary_sha)
for p,h in rederived['offline_checked_files'].items():read(p,h)
for p,h in reader['checked_source_metadata'].items():read(p,h)
for p,h in boundary['checked_source_metadata'].items():read(p,h)
read(boundary_note.parent/'INVENTORY.md','24e2444c2c445cc93961c1e3bc8b13868aeb9e520e9e99519908451e4e3fd527')
read(boundary_note.parent/'manifest.json','c83a05963ce00aa57776f9580d17c5fbd91c7bdd93912299db424f97afd119b8')
for name in ('rederive.py','rederive-tool-return.json','REVIEW.md','seal.py'):read(O/name)
ck('successful actual rederivation return',doc(O/'rederive-tool-return.json')['exit_code']==0)
ck('independent exact runtime map agreement',reader['recommended_complete_operational_capture_root_checked_files']==rederived['proposed_runtime_checked_files'])
ck('strict7 contained in proposed10',len(reader['strict_reader_required_checked_files_subset'])==7 and len(rederived['proposed_runtime_checked_files'])==10 and all(rederived['proposed_runtime_checked_files'].get(p)==h for p,h in reader['strict_reader_required_checked_files_subset'].items()))
ck('direct dependencies not silently omitted',reader['binding_and_selected_history_required_in_capture_root_checked_files']is False and len(rederived['separate_direct_authenticated_runtime_inputs'])==2)
ck('source-only reader note',all(reader[k]is False for k in ('actual_acceptance_created','actual_control_invoked','actual_source_review_issued','operational_source_or_consumer_loaded','runtime_admission','execution_authorization','proof_acceptance','full_port_complete')))
ck('source-only boundary note',boundary['execution_authorization']is boundary['proof_acceptance']is boundary['full_port_complete']is False)
ck('boundary reader independently agrees exact10 map',boundary['candidate_runtime_source_map']==rederived['proposed_runtime_checked_files'])
ck('boundary reader retains both direct inputs',boundary['separate_required_runtime_inputs']==rederived['separate_direct_authenticated_runtime_inputs']and boundary['binding_and_history_must_enter_later_actual_acceptance_map_and_U']is True)
ck('existing whole authority maps preserved',boundary['all_explicit_selected_map_authorities_remain_whole']is True and boundary['existing_mat_source_review_map_count_already_in_SC']==30)
runtime=rederived['proposed_runtime_checked_files']
review={'schema':'promotion_v13_capture_concrete_independent_source_review_v1','reviewer':'/root/control_adapters','source_review_passed':True,'blocking_findings':[],
 'source_generation':rederived['source_generation'],'exact_six_output_rederivation':ref(O/'rederivation.json'),'capture_issuer_reader_analysis':ref(reader_path),'boundary_materializer_reader_analysis':ref(boundary_note),'review_explanation':ref(O/'REVIEW.md'),
 'proposed_runtime_checked_files':runtime,'proposed_runtime_checked_file_count':10,'proposed_runtime_bytes':rederived['proposed_runtime_bytes'],'proposed_additional_packet_bytes':rederived['proposed_runtime_additional_bytes'],
 'separate_required_runtime_data_inputs':rederived['separate_direct_authenticated_runtime_inputs'],'separate_required_runtime_data_bytes':rederived['separate_direct_authenticated_runtime_input_bytes'],'later_U_retention_obligation':rederived['direct_inputs_future_retention_obligation'],
 'root_record_required_fields':reader['root_record_additional_required_fields'],'offline_checked_files':dict(sorted(checked.items())),'offline_checked_bytes':sum(sizes.values()),'rederivation_check_count':rederived['check_count'],'seal_checks':checks,'seal_check_count':len(checks),
 'runtime_map_semantics':'Proposed exact capture source-clearance checked_files only. Offline checked_files here are audit provenance, not a request for automatic recursive U expansion. Preserve every separate runtime reader, selected shallow map, fixed context and finite directory obligation. Root must issue actual clearance and select final U.',
 'actual_consumer_or_issuer_executed':False,'actual_request_or_acceptance_issued':False,'payload_hash_or_current_absence_claimed':False,'final_U_selected':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
review_ref=save(O/'review.json',review)
read(O/'review.json',review_ref['sha256'])
manifest=save(O/'manifest.json',{'schema':'promotion_v13_capture_concrete_independent_manifest_v1','files':dict(sorted(checked.items())),'file_count':len(checked),'bytes':sum(sizes.values()),'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_capture_concrete_independent_freeze_v1','review':review_ref,'manifest':manifest,'all_reviewed_files_rehashed':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'review':review_ref,'manifest':manifest,'freeze':freeze,'seal_checks':len(checks),'runtime_map_count':10,'runtime_admission':False,'full_port_complete':False},sort_keys=True))
