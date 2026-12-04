"""Root one-shot activation of the independently reviewed failed-native archive."""
import datetime, fcntl, hashlib, json, os, runpy, shutil, subprocess, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'
OUT=C/'evidence/native-conagua-failure-preservation-actual-launch-v4'
LOG=Path('/workspace/.proof-native/cloud-bootstrap/native-conagua-failure-preservation-v4.log')
checked={}
def require(x,m):
    if not x: raise RuntimeError(m)
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def bind(p,want=None):
    p=Path(p); require(p.resolve(strict=True)==p,'noncanonical input '+str(p))
    with p.open('rb')as f:h=hashlib.file_digest(f,'sha256').hexdigest()
    require(want is None or h==want,'changed '+str(p)); checked[str(p)]=h; return p
def read(p,h=None): return json.loads(bind(p,h).read_text())
def save(n,d):
    with (OUT/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated Python')
for n,v in os.environ.items():
    require(not v or not(n in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or n.startswith(('LD_','DYLD_'))),'active override '+n)
candidate=read(C/'native-conagua-failure-preservation-launch-candidate-v4.json','231b9bab430dfca476dba6cd09b586c0928afbb821e56b2c85ba35e2e1672bb4')
root=read(C/'native-conagua-failure-preservation-request-root-review-v4.json','d1c546a71a49581347b906ad40121bf5b633f1dc61be7888e41105c4b32b601b')
peer=read(C/'native-conagua-failure-preservation-request-independent-review-v4.json','7639378dd84f2fc197679905c14fb5e2a670a12c37500a5a814237f7ad5c762e')
require(root['source_recipe_review_passed']is True and not root['blocking_findings'],'root recipe review')
for record in (root,peer):
    for p,h in record['checked_files'].items():bind(p,h if isinstance(h,str)else h['sha256'])
for p,h in candidate['command_inputs_sha256'].items():bind(p,h)
python=bind('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
require(Path(sys.executable).resolve()==python and candidate['command_argv'][0]==str(python),'interpreter')
for key in ('proof_acceptance','build_integrity_accepted','successful_native_audit_run','full_port_complete'):
    require(candidate[key]is False and root[key]is False,'unchanged acceptance boundary')
previous=C/'evidence/failed-main-prefix1713-execute-actual-v2'
collection=read(previous/'tool-terminal-collection.json','6ebe90fa21a38236da7df40d8bd1a794d0a7e11e2e2771c9f5b8106608af7046')
outcome=read(previous/'outer-outcome.json','ecae975d5e42df738898121667863576bd9ef28011cc2cd6340b3d4ca428bd71')
require(collection['session_id']==53314 and type(collection['retained_result']['exit_code'])is int and collection['retained_result']['exit_code']==1,'latest actual terminal collection')
require(json.loads(collection['retained_result']['output'])==outcome and outcome['outer_exit_code']==1,'latest terminal outcome')
absence=read(previous/'post-terminal-group-absence.json','1306afcbb49c85f1bf3c1dc4507dfa3b2c7425a47e291fed08f3d7bf58af0928')
observation=read(previous/'root-failure-observation.json','0adf0e2e22105dbe090dd5793ac1cfd566dedb1220e05ba800ef3e9062b47a0f')
require(not any(absence[k]for k in ('members','errors','disappeared'))and len(absence['groups'])==82,'latest historical boundary')
receipt=read(observation['receipt'],observation['receipt_sha256'])
require(receipt['leader']in absence['leaders']and observation['session_id']==53314,'latest receipt/group binding')
parser=bind(C/'evidence/launch-hol-remaining100-actual-v5.py','0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns=runpy.run_path(str(parser),run_name='root_serial_admission_only')
for row in absence['observations']:
    parsed=ns['parse_proc_stat'](str(row['pid']),row['raw_stat'])
    require(all(parsed[k]==row[k]for k in ('pid','pgrp','start_ticks','state')),'retained raw process row')
fresh=[OUT,LOG,Path(candidate['output_directory']),Path(candidate['runner_evidence_root'])]
for p in fresh:require(not os.path.lexists(p)and p.parent.resolve(strict=True)==p.parent and p.parent.is_dir(),'fresh real destination '+str(p))
for i,p in enumerate(fresh):
    for q in fresh[i+1:]:require(not p.is_relative_to(q)and not q.is_relative_to(p),'overlapping outputs')
OUT.mkdir()
try: scan=ns['scan_groups'](absence['leaders'])
except ns['GroupScanRefusal']as e:save('scan-refusal.json',e.report);raise
runner=bind(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
rn=runpy.run_path(str(runner),run_name='root_memory_admission_only')
memory=rn['memory_sample'](); disk=shutil.disk_usage('/workspace').free
policy=candidate['resource_policy']
require(memory['effective_headroom_bytes']>=policy['minimum_headroom_bytes']and disk>=policy['minimum_disk_free_bytes'],'fresh resource admission')
with Path(candidate['shared_lock']).open('a')as lock:
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);fcntl.flock(lock,fcntl.LOCK_UN)
save('preflight.json',{'schema':'native_conagua_failure_archive_actual_preflight_v4','recorded_utc':now(),'checked_inputs':checked,'previous_session_id':53314,'memory':memory,'disk_free_bytes':disk,'group_absence':scan,'command_argv':candidate['command_argv'],'resource_policy':policy,'root_serial_slot_assigned':True,'outer_lock_held_during_execution':False,'proof_acceptance':False,'build_integrity_accepted':False,'full_port_complete':False})
save('launch-start.json',{'schema':'native_conagua_failure_archive_outer_start_v4','recorded_utc':now(),'launcher_pid':os.getpid(),'proof_acceptance':False,'full_port_complete':False})
started=now()
with LOG.open('xb')as stream: result=subprocess.run(candidate['command_argv'],cwd=R,stdout=stream,stderr=subprocess.STDOUT)
outcome={'schema':'native_conagua_failure_archive_outer_outcome_v4','started_utc':started,'finished_utc':now(),'outer_exit_code':result.returncode,'command_argv':candidate['command_argv'],'outer_log':str(LOG),'proof_acceptance':False,'build_integrity_accepted':False,'full_port_complete':False}
save('outer-outcome.json',outcome);print(json.dumps(outcome,sort_keys=True));sys.exit(result.returncode)
