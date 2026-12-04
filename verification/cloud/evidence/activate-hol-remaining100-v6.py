"""Root records the complete serial chain and issues a fresh one-shot HOL gate."""
import datetime, hashlib, json, os, stat, sys
from pathlib import Path
C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C / 'evidence/hol-remaining100-root-activation-v6'
LAUNCH = C / 'evidence/launch-hol-remaining100-actual-v6.py'
LSHA = 'e16ad264c9e9fc517bc2f2fb0da75bec5c84b7b12e38595a08296be0cd9a39e8'
PSHA = 'e2c56629b3509dfe79ed9bd4a89fedfac4af8da3174e80ee9551bc6b57df87b2'
checks = {}
def require(value, message):
    if not value: raise RuntimeError(message)
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def bind(path, digest=None):
    path = Path(path); before = path.lstat()
    require(path.resolve(strict=True) == path and stat.S_ISREG(before.st_mode), 'noncanonical regular input '+str(path))
    content = path.read_bytes(); actual = hashlib.sha256(content).hexdigest(); after = path.lstat()
    require(digest is None or actual == digest, 'changed bytes '+str(path))
    require(all(getattr(before,k)==getattr(after,k) for k in ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns')), 'changed identity '+str(path))
    checks[str(path)] = actual
    return content
def read(path,digest=None): return json.loads(bind(path,digest))
def ref(path):
    path=Path(path);bind(path);return {'path':str(path),'sha256':checks[str(path)]}
def save(name,value):
    path=OUT/name
    with path.open('x')as stream:
        json.dump(value,stream,indent=2,sort_keys=True,allow_nan=False);stream.write('\n');stream.flush();os.fsync(stream.fileno())
    return ref(path)
require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated unoptimized Python required')
python=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
require(Path(sys.executable).resolve(strict=True)==python,'selected Python')
bind(python,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
for name,value in os.environ.items():
    require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or name.startswith(('LD_','DYLD_'))),'active runtime override '+name)
rootpath=C/'hol-remaining100-outer-root-source-review-v6.json'
root=read(rootpath,'8b6de596448171c853f57dd6babbda766bc0adf0365449b61abd367be784fa51')
require(root['source_review_passed']is True and root['blocking_findings']==[],'root source clearance')
for path,digest in root['checked_files'].items():bind(path,digest)
planpath=C/'remaining100-outer-launch-candidate-v6.json';plan=read(planpath,PSHA)
raw=bind(LAUNCH,LSHA)
for path,digest in plan['source_pins'].items():bind(path,digest)
producerpath=C/'remaining100-linux-plan-v3.json';producer=read(producerpath,plan['producer_plan_sha256'])
for path,digest in producer['source_and_helper_pins'].items():bind(path,digest)
# No launcher or its local helpers are imported before all these source pins pass.
ns={'__name__':'root_gate_definitions_only','__file__':str(LAUNCH)}
exec(compile(raw,str(LAUNCH),'exec',dont_inherit=True,optimize=0),ns)
native=C/'evidence/native-conagua-failure-preservation-actual-launch-v4'
promotion=C/'evidence/persistent-string-promotion-actual-launch-v3'
preservation=C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1'
native_root=read(native/'root-terminal-observation.json','8d7e87a33d1a704e9d0f3345bdc1caa3b226a2cf70104bb2c2c7f75eeca4acb4')
preservation_root=read(preservation/'root-terminal-observation.json','8d0eff187ccea7bdee754e17af6342e5decf75cfc420fa6ac7cca24f8c331070')
result=read('/workspace/.proof-native/linux-persistent-string-promotion-v3/partial-extension-result.json','45ba90d911710defa0b8ade80f61721e1361e2b9a7d93c0e61e5e56465d6a791')
require(len(result['commands'])==40 and result['status']=='not_passed','all40 failed-generation commands')
refs=[{'path':row['receipt'],'sha256':row['receipt_sha256']} for row in result['commands']]
latest=read(preservation/'post-terminal-group-absence.json')
require(len(latest['leaders'])==124 and len(latest['groups'])==124 and not any(latest[k]for k in ('members','errors','disappeared')),'latest124 group absence')
baseline=plan['predecessors']['execute53314'];baseline_absence=read(baseline['absence'],baseline['pins'][baseline['absence']])
leaders=list(baseline_absence['leaders']);require(len(leaders)==82,'baseline82')
jobs=[]
for session,base,receipts,exitcode in [(12663,native,[native_root['receipt']],0),(27377,promotion,refs,1),(2664,preservation,[preservation_root['receipt']],0)]:
    collection=read(base/'outer-session-collection.json');outcome=read(base/'outer-outcome.json');start=read(base/'launch-start.json')
    require(collection['session_id']==session and collection['tool_result']['exit_code']==exitcode and json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==exitcode,'collected terminal identity')
    for receipt in receipts:
        row=read(receipt['path'],receipt['sha256']);leaders.append(row['leader'])
    jobs.append({'session_id':session,'collection':ref(base/'outer-session-collection.json'),'outcome':ref(base/'outer-outcome.json'),'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':exitcode,'receipt_refs':receipts,'unrecorded_child_group_identity':False,'launcher_pid':start['launcher_pid'],'all_command_receipts_listed':True})
ns['exact_leaders'](latest['leaders'],leaders)
for path in (OUT,Path(plan['build_dir']),Path(plan['evidence_dir']),Path(plan['outer_log']),Path(plan['outer_evidence_dir'])):
    require(not os.path.lexists(path) and path.parent.resolve(strict=True)==path.parent,'fresh real destination '+str(path))
OUT.mkdir()
try: scan=ns['scan_groups'](leaders)
except Exception as error:
    save('scan-refusal.json',getattr(error,'report',{'error':str(error)}));raise
absent_pids=[read(C/'evidence/hol-remaining100-actual-launch-v5/launch-start.json')['launcher_pid'],baseline['launcher_pid']]+[job['launcher_pid']for job in jobs]
require(all(row['pid']not in absent_pids for row in scan['observations']),'prior launcher present')
scan.update(schema='hol_remaining100_root_one_shot_absence_v1',leaders=leaders,proof_acceptance=False,full_port_complete=False)
absence=save('fresh-root-absence.json',scan)
gate={'schema':'hol_remaining100_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':now(),'plan':ref(planpath),'launcher':{'path':str(LAUNCH),'sha256':LSHA},'producer_plan':ref(producerpath),'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],'destinations':{'build':plan['build_dir'],'evidence':plan['evidence_dir'],'log':plan['outer_log'],'outer_evidence':plan['outer_evidence_dir']},'baseline_execute_absence':{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]},'intervening_jobs':jobs,'fresh_root_absence':absence,'proof_acceptance':False,'full_port_complete':False}
gate_ref=save('one-shot-gate.json',gate)
snapshot=ns['Snapshot']()
previous={'leaders':baseline_absence['leaders'],'required_absent_pids':absent_pids[:2],'latest_absence_finished':baseline_absence['finished_utc']}
validated=ns['root_scheduling_gate'](snapshot,plan,gate_ref['path'],gate_ref['sha256'],previous);snapshot.finish()
save('root-activation-record.json',{'schema':'hol_remaining100_root_activation_v6','recorded_utc':now(),'source_review':ref(rootpath),'checked_inputs':checks,'gate':gate_ref,'all_actual_serial_jobs_after53314':[12663,27377,2664],'all_command_receipt_counts':[1,40,1],'group_count':len(leaders),'readonly_payload_collection6555_is_not_new_proof_or_archive_job':True,'preimport_guard_applied_before_launcher_definitions':True,'validated_gate':validated,'launch_still_requires_full_outer_preflight_and_producer_toolchain_reauthentication':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'gate':gate_ref,'groups':len(scan['groups']),'raw_rows':len(scan['observations'])}))
