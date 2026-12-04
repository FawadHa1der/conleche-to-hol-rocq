"""Root serial activation of exact failed694generation3 preservation."""
import datetime,hashlib,json,os,runpy,shutil,sys
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');R=C.parent.parent
O=C/'evidence/persistent-string-promotion-generation3-preservation-actual-v1'
D=C/'evidence/persistent-string-promotion-failure-v3'
E=Path('/workspace/.proof-native/persistent-string-promotion-generation3-preservation-jobs-v1')
W=C/'evidence/preserve-persistent-string-promotion-generation3-failure-v1.py'
WH='9e19cd84afd8f23ba7663f218b66716dff8a80c38761192d1a44e49b0c056975'
PY=Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12');PH='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
checks={}
def req(x,m):
    if not x:raise RuntimeError(m)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def bind(p,h=None):
    p=Path(p);req(p.resolve(strict=True)==p,'canonical input');b=p.read_bytes();g=hashlib.sha256(b).hexdigest();req(h is None or h==g,'changed '+str(p));checks[str(p)]=g;return b
def read(p,h=None):return json.loads(bind(p,h))
def save(n,d):
    with (O/n).open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
req(sys.flags.isolated and sys.flags.optimize==0 and sys.dont_write_bytecode and Path(sys.executable).resolve()==PY,'isolated Python');bind(PY,PH)
for n,v in os.environ.items():req(not v or not(n in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES')or n.startswith(('LD_','DYLD_'))),'active override '+n)
reviewpath=C/'evidence/persistent-string-promotion-generation3-preservation-script-review-v1.json';review=read(reviewpath,'b3fff74c6709f216b4818c9a32cca6ef55382cfb7fbc0a2038ddda1d7bc2d9af')
req(review['actual_preservation_authorized_after_fresh_serial_admission']is True and review['source_sha256']==WH,'root source review');bind(W,WH)
for p,h in review['pins'].items():bind(p,h)
prior=C/'evidence/persistent-string-promotion-actual-launch-v3';col=read(prior/'outer-session-collection.json');out=read(prior/'outer-outcome.json');start=read(prior/'launch-start.json')
req(col['session_id']==27377 and col['tool_result']['exit_code']==1 and json.loads(col['tool_result']['output'])==out and out['outer_exit_code']==1,'latest collected failure')
absence=read(prior/'post-terminal-all-serial-groups-absence.json');req(len(absence['groups'])==123 and not any(absence[k]for k in ('members','errors','disappeared')),'latest123groups')
parser=C/'evidence/launch-hol-remaining100-actual-v5.py';bind(parser,'0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7');ns=runpy.run_path(str(parser),run_name='root_preservation_scan_only')
for p in (O,D,E):req(not os.path.lexists(p)and p.parent.resolve(strict=True)==p.parent and p.parent.is_dir(),'fresh real destination')
O.mkdir()
try:scan=ns['scan_groups'](absence['leaders'])
except ns['GroupScanRefusal']as e:save('scan-refusal.json',e.report);raise
req(start['launcher_pid']not in [p['pid']for p in scan['observations']],'previous launcher absent')
runner=C/'linux_job.py';bind(runner,'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6');rn=runpy.run_path(str(runner),run_name='root_frozen_archive_runner')
memory=rn['memory_sample']();disk=shutil.disk_usage('/workspace').free;req(memory['effective_headroom_bytes']>=9*2**30 and disk>=2*2**30,'resource admission')
guard="""import hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]);h=sys.argv[2]
if p.resolve(strict=True)!=p or not sys.flags.isolated or sys.flags.optimize or not sys.dont_write_bytecode:raise RuntimeError('guard flags/path')
raw=p.read_bytes()
if hashlib.sha256(raw).hexdigest()!=h:raise RuntimeError('guard hash')
sys.argv=[str(p)]
exec(compile(raw,str(p),'exec',dont_inherit=True,optimize=0),{'__name__':'__main__','__file__':str(p),'__package__':None,'__spec__':None})
"""
command=[str(PY),'-I','-B','-c',guard,str(W),WH]
inputs=sorted(set(review['pins'])|{str(W),str(reviewpath),str(PY),str(runner),str(Path(__file__).absolute())})
outputs=[D/n for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
save('preflight.json',{'schema':'promotion_generation3_preservation_preflight_v1','recorded_utc':now(),'checked_inputs':checks,'memory':memory,'disk_free_bytes':disk,'group_absence':scan,'command_argv':command,'root_serial_slot_assigned':True,'rss_cap_bytes':2*2**30,'reserve_bytes':7*2**30,'timeout_seconds':600,'proof_acceptance':False,'full_port_complete':False})
save('launch-start.json',{'schema':'promotion_generation3_preservation_start_v1','recorded_utc':now(),'launcher_pid':os.getpid(),'proof_acceptance':False,'full_port_complete':False})
started=now();attempt,receipt=rn['run'](command,R,E,[Path(p)for p in inputs],outputs,600,2*2**30,7*2**30)
exitcode=0 if receipt['status']=='command_passed_not_proof_accepted'else 1
out={'schema':'promotion_generation3_preservation_outer_outcome_v1','started_utc':started,'finished_utc':now(),'outer_exit_code':exitcode,'command_argv':command,'attempt':str(attempt),'receipt_sha256':hashlib.sha256((attempt/'receipt.json').read_bytes()).hexdigest(),'runner_status':receipt['status'],'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
save('outer-outcome.json',out);print(json.dumps(out,sort_keys=True));sys.exit(exitcode)
