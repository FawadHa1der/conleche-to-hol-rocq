"""Source-only exact actual-schema retarget; no actual verifier invocation."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';O=Path(__file__).parent;L=E/'persistent-string-promotion-boundary-preparation-root-launch-v11';pins={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def need(value,message):
 if not value:raise AssertionError(message)
 checks.append(message)
def read(p,h):
 b=p.read_bytes();need(sha(b)==h,'authenticated '+str(p));pins[str(p)]=h;return b
def write(p,b):
 with p.open('xb')as f:f.write(b)
old=read(O/'validate_failure.draft01.py','bcf49db17956143b672eda352d2d815aaaa9349f9c944989bad22ec96b1296ee');config=json.loads(read(O/'INPUTS.json','6c76d3700cf6acf532f0cc8b236a52a8c54fb600194406d79f05b80964bbd54d'));before=copy.deepcopy(config)
quiet=json.loads(read(L/'writer-quiescence.json','7b590b2d8010a15d4cc6c2d991bb3cbeead1fcbd0f38fdad9df8d733e6f2db2f'));issue=json.loads(read(L/'issue-tool-return.json','ea9714267c12771b5c870e99b86cf4284ce02e92314568718a44ccfbba08a87e'))
read(E/'persistent-string-promotion-v13-preparation-failure-root-v2/source-review-findings-v1.json','db27a1f9cf5b19bb56dc1ed47ef450669498c4c43224ad2bd6713cbb2178230e')
read(O/'independent-v1/review-final.json','27007f0c7afe0b14bb2834184243d2e00f5cd9726f6d4ce2f0205cf6b52aaf8c')
need(set(issue['arguments'])=={'cmd','workdir','max_output_tokens'},'observed exact three issuer argument fields')
qkeys=set('schema issuer recorded_utc explicit_quiescent_agent_pairs last_ordinary_job_session_id root_other_proof_or_capture_session_running fresh_physical_process_absence_claim declaration checked_source_admission_pins proof_acceptance full_port_complete'.split());need(set(quiet)==qkeys,'observed closed eleven-field source-writer quiescence')
need(quiet['schema']=='promotion_v13_root_source_writer_quiescence_v1'and quiet['issuer']=='root'and quiet['last_ordinary_job_session_id']==87576 and quiet['root_other_proof_or_capture_session_running']is False and quiet['fresh_physical_process_absence_claim']is False,'actual recorded quiescence scope')
config['expected_recorded_quiescent_agent_pairs']=quiet['explicit_quiescent_agent_pairs'];config['expected_recorded_quiescence_declaration']=quiet['declaration'];config['expected_recorded_source_admission_pins']=quiet['checked_source_admission_pins'];cb=enc(config)
need(config['refs']==before['refs']and len(config['refs'])==34,'all thirty-four actual metadata inputs unchanged')
s=old.decode();edits=[]
def replace(a,b):
 global s
 need(s.count(a)==1,'one source edit '+a[:100]);s=s.replace(a,b);edits.append({'old':a,'new':b})
replace("INPUTS=HERE/'INPUTS.json';INPUTS_SHA='6c76d3700cf6acf532f0cc8b236a52a8c54fb600194406d79f05b80964bbd54d';INPUTS_BYTES="+str(len(enc(before))),"INPUTS=HERE/'INPUTS.draft02.json';INPUTS_SHA='"+sha(cb)+"';INPUTS_BYTES="+str(len(cb)))
replace("set(issuer_args)=={'cmd','workdir','yield_time_ms','max_output_tokens'}","set(issuer_args)=={'cmd','workdir','max_output_tokens'}")
replace("integer(issuer_args['yield_time_ms'],1);integer(issuer_args['max_output_tokens'],1)","integer(issuer_args['max_output_tokens'],1)")
oldquiet=""" quiet=docs['quiescence'];need(quiet['issuer']=='root'and quiet['physical_process_scan_performed']is False and quiet['last_ordinary_proof_audit_or_archive_session']==87576,'recorded quiescence scope');no_authority(quiet)
 need(quiet['root_control_file_writes_only_during_capture']is True,'only root control writes during capture')
 for key in FALSE_KEYS:need(quiet[key]is False,'quiescence record no authority '+key)
"""
newquiet=""" quiet=docs['quiescence'];need(set(quiet)==set('schema issuer recorded_utc explicit_quiescent_agent_pairs last_ordinary_job_session_id root_other_proof_or_capture_session_running fresh_physical_process_absence_claim declaration checked_source_admission_pins proof_acceptance full_port_complete'.split()),'closed actual source-writer quiescence schema')
 need(quiet['schema']=='promotion_v13_root_source_writer_quiescence_v1'and quiet['issuer']=='root'and type(quiet['last_ordinary_job_session_id'])is int and quiet['last_ordinary_job_session_id']==87576,'recorded source-writer quiescence role/history');no_authority(quiet)
 need(quiet['fresh_physical_process_absence_claim']is False and quiet['root_other_proof_or_capture_session_running']is False,'recorded declarations; no physical process-absence claim')
 need(quiet['explicit_quiescent_agent_pairs']==config['expected_recorded_quiescent_agent_pairs']and quiet['declaration']==config['expected_recorded_quiescence_declaration'],'exact recorded writer pairs and declaration')
 need(quiet['checked_source_admission_pins']==config['expected_recorded_source_admission_pins'],'exact declared source-admission pin map')
 for role in ['issuer','capture_root']:need(quiet['checked_source_admission_pins'][refs[role]['path']]==refs[role]['sha256'],'recorded quiescence known input pin '+role)
"""
replace(oldquiet,newquiet);replace("HERE/'validate_failure.draft01.py'","HERE/'validate_failure.draft02.py'")
new=s.encode();tree=ast.parse(new);oldtree=ast.parse(old);funcs={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};same=[]
for n in oldtree.body:
 if isinstance(n,ast.FunctionDef)and n.name not in ['validate_documents','main']:
  need(ast.get_source_segment(old.decode(),n)==ast.get_source_segment(s,funcs[n.name]),'unchanged function '+n.name);same.append(n.name)
need("utc(outcome['finished_utc'])<=utc(poll['recorded_utc'])<=utc(collection['recorded_utc'])"in s,'strict chronology unchanged')
need(all(key not in ast.get_source_segment(s,funcs['validate_documents'])for key in ['physical_process_scan_performed','last_ordinary_proof_audit_or_archive_session','root_control_file_writes_only_during_capture']),'no unsupported old quiescence fields')
write(O/'INPUTS.draft02.json',cb);write(O/'validate_failure.draft02.py',new)
report={'schema':'promotion_v13_retry_failure_actual_schema_delta_v2','selected_source':{'path':str(O/'validate_failure.draft02.py'),'sha256':sha(new),'bytes':len(new)},'unselected_source':{'path':str(O/'validate_failure.draft01.py'),'sha256':sha(old)},'inputs':{'path':str(O/'INPUTS.draft02.json'),'sha256':sha(cb),'bytes':len(cb)},'unchanged_actual_input_count':34,'unchanged_actual_metadata_bytes':41697320,'actual_schema_findings_resolved':['issuer receipt exact three argument keys; no invented yield default','actual recorded source-writer quiescence fields only; no unsupported physical/gate/compiler claim'],'unchanged_functions':same,'source_edits':edits,'observed_source_metadata_pins':pins,'check_count':len(checks),'checks':checks,'actual_verifier_or_reader_or_full_journal_invoked':False,'prior_source_and_reviews_preserved':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};rb=enc(report);write(O/'actual-schema-conservation-v2.json',rb)
print(json.dumps({'source_sha256':sha(new),'source_bytes':len(new),'inputs_sha256':sha(cb),'inputs_bytes':len(cb),'checks':len(checks),'conservation_sha256':sha(rb),'actual_validator_invoked':False,'full_port_complete':False},sort_keys=True))
