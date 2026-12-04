"""One-shot root admission for two dependency checks and the whole1713 kernel."""
import datetime, fcntl, hashlib, json, os, runpy, shutil, subprocess, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
OUT=C/'evidence/failed-main-prefix1713-execute-actual-v2'
checked={}
def require(x,m):
    if not x:raise RuntimeError(m)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def bind(p,want=None):
    p=Path(p);require(p.resolve(strict=True)==p,'noncanonical input: '+str(p))
    with p.open('rb')as f:h=hashlib.file_digest(f,'sha256').hexdigest()
    require(want is None or h==want,'changed input: '+str(p));checked[str(p)]=h;return p
def read(p,h=None):return json.loads(bind(p,h).read_text())
def save(n,d):
    with (OUT/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
require(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode,'isolated Python required')
for n,v in os.environ.items():
    require(not v or not(n in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or n.startswith(('LD_','DYLD_'))),'active runtime override: '+n)
candidate=read(C/'failed-main-prefix1713-execute-actual-candidate-v2.json','a4198eafeb3f1334d7a0c62c924919579f78da901e5f5e9bd20c5a520c26fbfc')
require(candidate['root_concrete_execute_review_passed']is True and candidate['execution_authorized_subject_to_current_serial_admission']is True,'concrete review')
for p,h in candidate['expected_input_sha256_except_self'].items():bind(p,h)
peer=read(C/'failed-main-prefix1713-preparation-independent-review-v2.json','289afdc3075e903dcf8bc657b1419ce9b531d29c85524b82884f337699c8c453')
for p,h in peer['checked_files'].items():bind(p,h if isinstance(h,str)else h['sha256'])
python=bind('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12','fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
require(Path(sys.executable).resolve()==python and candidate['command_argv'][0]==str(python),'interpreter')
for n in ('proof_acceptance','usable_as_origin','full_port_complete'):require(candidate[n]is False,'false boundary')
base=C/'evidence/failed-main-prefix1713-preparation-audit-launch-v2'
collection=read(base/'outer-session-collection.json');outcome=read(base/'outer-outcome.json')
require(collection['session_id']==38403 and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==0,'latest collected exit')
require(json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==0,'latest outcome')
absence=read(candidate['latest_absence']['path'],candidate['latest_absence']['sha256'])
require(not absence['members']and not absence['errors']and not absence['disappeared'],'prior absence')
parser=bind(C/'evidence/launch-hol-remaining100-actual-v5.py','0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns=runpy.run_path(str(parser),run_name='root_serial_scan_only')
fresh=[OUT,Path(candidate['outer_log']),*[Path(p)for p in candidate['fresh_execution_paths']]]
for p in fresh:require(not os.path.lexists(p)and p.parent.resolve(strict=True)==p.parent and p.parent.is_dir(),'fresh real destination: '+str(p))
OUT.mkdir()
try:scan=ns['scan_groups'](absence['leaders'])
except ns['GroupScanRefusal']as e:save('scan-refusal.json',e.report);raise
sys.path.insert(0,str(C))
import linux_job
memory=linux_job.memory_sample();disk=shutil.disk_usage('/workspace').free
require(memory['effective_headroom_bytes']>=candidate['minimum_headroom_bytes']and disk>=candidate['minimum_disk_free_bytes'],'resource admission')
# Probe availability only. The direct producer owns three later acquisitions.
with Path('/workspace/.proof-linux/proof.lock').open('a')as lock:
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);fcntl.flock(lock,fcntl.LOCK_UN)
save('preflight.json',{'schema':'prefix1713_actual_execute_preflight_v2','recorded_utc':now(),'checked_inputs':checked,'memory':memory,'disk_free_bytes':disk,'group_absence':scan,'command_argv':candidate['command_argv'],'exact_runtime_environment_sha256':candidate['runtime_environment_sha256'],'root_serial_slot_assigned':True,'outer_lock_held_during_execution':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False})
save('launch-start.json',{'schema':'prefix1713_actual_execute_outer_start_v2','recorded_utc':now(),'launcher_pid':os.getpid(),'proof_acceptance':False,'full_port_complete':False})
started=now()
with Path(candidate['outer_log']).open('xb')as stream:
    result=subprocess.run(candidate['command_argv'],cwd=R,stdout=stream,stderr=subprocess.STDOUT)
outcome={'schema':'prefix1713_actual_execute_outer_outcome_v2','started_utc':started,'finished_utc':now(),'outer_exit_code':result.returncode,'command_argv':candidate['command_argv'],'outer_log':candidate['outer_log'],'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
save('outer-outcome.json',outcome);print(json.dumps(outcome,sort_keys=True));sys.exit(result.returncode)
