"""Root issues the exact one-shot gate after all actual serial terminals."""
import datetime, hashlib, json, os, runpy, stat, sys
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');R=C.parent.parent
OUT=C/'evidence/persistent-string-promotion-root-activation-v3'
LAUNCH=C/'evidence/launch-persistent-string-promotion-actual-v5.py'
LSHA='6dadae1dd26d72cb6623a165022bfd82c71c32dbffecfcd60f1d5af88b5241ec'
checks={}
def require(x,m):
    if not x:raise RuntimeError(m)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def bind(p,h=None):
    p=Path(p);data=p.read_bytes();got=hashlib.sha256(data).hexdigest();require(h is None or h==got,'changed '+str(p));checks[str(p)]=got;return data
def read(p,h=None):return json.loads(bind(p,h))
def ref(p):p=Path(p);bind(p);return {'path':str(p),'sha256':checks[str(p)]}
def save(n,d):
    p=OUT/n
    with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
    return ref(p)
require(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated Python')
require(Path(sys.executable).resolve(strict=True)==Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'),'selected Python')
bind(Path(sys.executable).resolve(),'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
for n,v in os.environ.items():require(not v or not(n in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or n.startswith(('LD_','DYLD_'))),'active runtime override '+n)
root=read(C/'persistent-string-promotion-launcher-root-source-review-v5.json','791cc88ea8621622a328d37307dfc36cd4cf8f355e4969d2a070746ee382425b')
require(root['source_review_passed']is True and not root['blocking_findings'],'root source review')
for p,h in root['checked_files'].items():bind(p,h)
planpath=C/'persistent-string-promotion-launcher-candidate-v5.json';plan=read(planpath,'81c8394e9b3b879bbad3e795ab00ac3d607d7872426212a32e27c2f024b5e673')
raw=bind(LAUNCH,LSHA);require(LAUNCH.resolve(strict=True)==LAUNCH,'canonical launcher')
base=C/'evidence/failed-main-prefix1713-execute-actual-v2';archive=C/'evidence/native-conagua-failure-preservation-actual-launch-v4'
pc=read(base/'normalized-outer-session-collection.json','819d10a97a1f4d529f57f8b205e95f9a56823f2f1a3b1216bc0d569325a4dce1')
original=read(base/'tool-terminal-collection.json','6ebe90fa21a38236da7df40d8bd1a794d0a7e11e2e2771c9f5b8106608af7046')
require(pc['tool_result']==original['retained_result']and pc['recorded_utc']==original['collected_by_root_utc'],'exact normalized prior collection')
ac=read(archive/'outer-session-collection.json','8f41df8ecc23fb5d4f271d1f708397a644a9f8e1618d489c29fd8b3619a3bd72')
ar=read(archive/'root-terminal-observation.json','8d7e87a33d1a704e9d0f3345bdc1caa3b226a2cf70104bb2c2c7f75eeca4acb4')
require(ar['preservation_complete_with_recorded_scope']is True and ar['original_native_failure_retained']is True,'archive terminal verification')
latest=read(archive/'post-terminal-group-absence.json','3148314ad131da8ec5ae0b353f69bd8d0507c93da5225110f23ea3df6f44897d')
require(len(latest['groups'])==83 and not any(latest[k]for k in ('members','errors','disappeared')),'latest83 absence')
jobs=[]
for session,b,collection,receipt,exitcode in [(53314,base,pc,read(base/'failed-main-prefix-result.json')['commands'][0],1),(12663,archive,ac,ar['receipt'],0)]:
    cpath=b/('normalized-outer-session-collection.json'if session==53314 else'outer-session-collection.json')
    outcome=read(b/'outer-outcome.json');start=read(b/'launch-start.json')
    require(collection['session_id']==session and collection['tool_result']['exit_code']==exitcode and json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==exitcode,'terminal outcome')
    rp=Path(receipt['receipt']if session==53314 else receipt['path']);rh=receipt['receipt_sha256']if session==53314 else receipt['sha256'];rr=read(rp,rh)
    require(rr['leader']in latest['leaders'],'receipt leader absent from latest union')
    jobs.append({'session_id':session,'collection':ref(cpath),'outcome':ref(b/'outer-outcome.json'),'collection_schema':collection['schema'],'outcome_schema':outcome['schema'],'exit_code':exitcode,'receipt_refs':[{'path':str(rp),'sha256':rh}],'unrecorded_child_group_identity':False,'launcher_pid':start['launcher_pid'],'all_command_receipts_listed':True})
for p in (OUT,Path('/workspace/.proof-native/linux-persistent-string-promotion-v3'),Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log'),C/'evidence/persistent-string-promotion-actual-launch-v3'):
    require(not os.path.lexists(p)and p.parent.resolve(strict=True)==p.parent and p.parent.is_dir(),'fresh real output '+str(p))
OUT.mkdir()
ns={'__name__':'root_gate_definitions_only','__file__':str(LAUNCH)};exec(compile(raw,str(LAUNCH),'exec',dont_inherit=True,optimize=0),ns)
try:scan=ns['scan_groups'](latest['leaders'])
except Exception as e:
    save('scan-refusal.json',getattr(e,'scan_report',{'error':str(e)}));raise
absent_pids=[j['launcher_pid']for j in jobs]+[read(C/'evidence/hol-remaining100-actual-launch-v5/launch-start.json')['launcher_pid']]
require(all(x['pid']not in absent_pids for x in scan['observations']),'prior launcher present')
scan.update(schema='persistent_string_promotion_root_one_shot_absence_v1',leaders=latest['leaders'],proof_acceptance=False,full_port_complete=False)
absence=save('fresh-root-absence.json',scan)
baseline=plan['predecessors']['audit38403']
gate={'schema':'persistent_string_promotion_root_one_shot_schedule_v1','issuer':'root','one_shot':True,'serial_slot_assigned':True,'all_intervening_jobs_listed':True,'issued_utc':now(),'plan':ref(planpath),'launcher':{'path':str(LAUNCH),'sha256':LSHA},'recipe_sha256':plan['recipe']['sha256'],'expected_request_sha256':plan['expected_request_sha256'],'destinations':{'build':'/workspace/.proof-native/linux-persistent-string-promotion-v3','log':'/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v3.log','outer_evidence':str(C/'evidence/persistent-string-promotion-actual-launch-v3')},'baseline_audit_absence':{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]},'intervening_jobs':jobs,'fresh_root_absence':absence,'proof_acceptance':False,'full_port_complete':False}
gate_ref=save('one-shot-gate.json',gate);gp=Path(gate_ref['path'])
require(gp.resolve(strict=True)==gp and gp.is_relative_to(C/'evidence')and stat.S_ISREG(gp.lstat().st_mode),'root canonical gate containment')
save('root-activation-record.json',{'schema':'persistent_string_promotion_v3_root_activation','recorded_utc':now(),'checked_inputs':checks,'gate':gate_ref,'canonical_gate_path_equals_lexical':True,'all_actual_serial_jobs_after38403':[53314,12663],'retained_payload_collection_session6555_is_readonly_terminal_collection_not_new_archive_or_proof_job':True,'source_recipe_review_and_canonical_gate_condition_satisfied':True,'launch_still_requires_outer_full_preflight_and_frozen_producer_original_origin_recheck':True,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'gate':gate_ref,'groups':len(scan['groups']),'raw_rows':len(scan['observations'])}))
