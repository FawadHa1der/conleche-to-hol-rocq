"""Root's sole serial, monitored read-only preparation audit admission."""
import datetime, hashlib, json, os, runpy, shutil, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'
OUT=C/'evidence/failed-main-prefix1713-preparation-audit-launch-v2'
REPORT=C/'evidence/failed-main-prefix1713-preparation-audit-v2'
EVIDENCE=Path('/workspace/.proof-native/worker-count-decision-prefix1713-prepare-audit-v2-evidence')
PYTHON=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
WORKER=C/'evidence/verify-prefix1713-preparation-actual-v2.py'
checked={}
def require(x,m):
    if not x:raise RuntimeError(m)
def bind(p,want=None):
    p=Path(p);require(p.resolve(strict=True)==p,'input alias')
    with p.open('rb') as f:h=hashlib.file_digest(f,'sha256').hexdigest()
    require(want is None or h==want,'changed input: '+str(p));checked[str(p)]=h;return p
def save(name,obj):
    with (OUT/name).open('x')as f:json.dump(obj,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
require(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode,'Python flags')
for name,value in os.environ.items():
    require(not value or not (name in ('PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or name.startswith(('LD_','DYLD_'))),'active runtime override: '+name)
bind(PYTHON,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
require(Path(sys.executable).resolve()==PYTHON,'Python executable')
bind(WORKER,'80b91110da1ba9a777f2c7b360017d025a806a45cd524e97a98841593b8ca8e6')
bind(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6')
bind(C/'failed-main-prefix1713-preparation-audit-wrapper-independent-source-review-v1.json','ed3f12b66d98ed88291e8a5e0cf13cf9842416a535a65bb0cefc7ff9779704db')
bind(C/'rocq_failed_main_prefix_common_v3.py','f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79')
bind(C/'rocq_failed_main_prefix_v3.py','e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae')
terminal=C/'evidence/failed-main-prefix1713-preparation-actual-v2'
record=json.loads(bind(terminal/'root-preparation-terminal-observation.json','79b65028c47933aedfae1e13ac37d6eecc4fdbfeff3113c09c5ee77aa7582a3d').read_text())
collection=json.loads(bind(terminal/'outer-session-collection.json').read_text());outcome=json.loads(bind(terminal/'outer-outcome.json').read_text())
require(collection['session_id']==28530 and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==0,'collected preparation exit')
require(json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==0,'preparation outcome')
bind(record['receipt']['path'],record['receipt']['sha256'])
for p,h in record['outputs'].items():bind(p,h)
prior=json.loads(bind(terminal/'post-terminal-group-absence.json').read_text())
require(not prior['members'] and not prior['errors'] and not prior['disappeared'],'old scan')
parser=bind(C/'evidence/launch-hol-remaining100-actual-v5.py','0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns=runpy.run_path(str(parser),run_name='root_audit_scan_only')
for p in (OUT,REPORT,EVIDENCE):
    require(not os.path.lexists(p) and p.parent.resolve(strict=True)==p.parent and p.parent.is_dir(),'fresh canonical output parent')
OUT.mkdir()
try:scan=ns['scan_groups'](prior['leaders'])
except ns['GroupScanRefusal']as e:save('scan-refusal.json',e.report);raise
sys.path.insert(0,str(C))
import linux_job
memory=linux_job.memory_sample();disk=shutil.disk_usage('/workspace').free
require(memory['effective_headroom_bytes']>=9*2**30 and disk>=4*2**30,'resources')
save('preflight.json',{'schema':'prefix1713_preparation_readonly_audit_admission_v2','memory':memory,'disk_free_bytes':disk,'checked_inputs':checked,'groups':scan,'root_serial_slot_assigned':True,'proof_acceptance':False,'full_port_complete':False})
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
attempt,receipt=linux_job.run([str(PYTHON),'-I','-B',str(WORKER)],R,EVIDENCE,[Path(p)for p in checked],[REPORT/n for n in ('verified-metadata.json','verified-artifacts.json','report.json')],1800,2*2**30,7*2**30)
exit_code=0 if receipt['status']=='command_passed_not_proof_accepted' and receipt['exit_code']==0 and receipt['failure']is None else 1
outcome={'schema':'prefix1713_preparation_readonly_audit_outer_outcome_v2','started_utc':started,'finished_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'attempt':str(attempt),'receipt_sha256':linux_job.sha(attempt/'receipt.json'),'outer_exit_code':exit_code,'runner_status':receipt['status'],'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
save('outer-outcome.json',outcome);print(json.dumps(outcome,sort_keys=True));sys.exit(exit_code)
