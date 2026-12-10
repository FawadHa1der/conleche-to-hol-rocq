"""Root one-shot gate-writer authorization after actual independent terminal acceptance."""
import datetime,hashlib,json,os,shlex,shutil
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-source-v1';O=E/'persistent-string-promotion-gate-materialization-root-launch-v1'
def doc(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,v):
    raw=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def ref(p,d):return {'path':str(p),'sha256':d}
request=doc(H/'root-request-template.json','7495e54cceaf2a3cd692a27c5e2915a3361bdabd059ee3aed3bc5479f03205f6')
command=doc(H/'command-template.json','603045799c8fe526709b8188846f925dd3e7cc536f47b8131001504a055889a9')
values={'root_source_review':ref(C/'persistent-string-promotion-gate-materialization-root-source-review-v1.json','d0f572f4c52d6a9e52a7a7ec79ee8bcfb2c81725ed55dadd5aaa758152c5e89f'),'capsule':ref(C/'persistent-string-promotion-final-boundary-review-root-capsule-v2.json','8526252c6b62615b591424e3f124581d3bffbef1b04ec78176f546de2a86df64'),'independent_boundary_review':ref(E/'persistent-string-promotion-final-boundary-review-v1/independent-final-boundary-review.json','079db31d30d02de58b67c0058f0ad4d4ed06411b54849f729ac4fc66b39f0c03'),'preparation_root_acceptance':ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v2.json','d36fbb63a31709af030d360445ae97bb01e61577d34812f7ac08d97768859e43'),'boundary_root_acceptance':ref(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v1.json','be154f3a5fdb514ae401077ca588eb2327c8d77b67f44334aa601438aa81381a')}
records={k:doc(Path(v['path']),v['sha256'])for k,v in values.items()}
assert records['root_source_review']['source_review_passed']is True and records['root_source_review']['blocking_findings']==[]
assert records['preparation_root_acceptance']['actual_full_preparation_accepted']is True and records['boundary_root_acceptance']['actual_boundary_terminal_accepted']is True
assert records['boundary_root_acceptance']['capsule']==values['capsule']and records['boundary_root_acceptance']['independent_boundary_review']==values['independent_boundary_review']
assert records['independent_boundary_review']['actual_boundary_review_passed']is True and records['independent_boundary_review']['blocking_findings']==[]
assert records['independent_boundary_review']['checked_files']=={**records['capsule']['input_refs'],values['capsule']['path']:values['capsule']['sha256']}
for p in (E/'persistent-string-promotion-gate-materialization-v1',E/'persistent-string-promotion-boundary-bindings-v9/root-one-shot-gate.json',C/'persistent-string-promotion-gate-materialization-root-request-v1.json'):
    assert not p.exists()and not p.is_symlink()
mem={line.split(':')[0]:int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines()};limit=int(Path('/sys/fs/cgroup/memory.max').read_text());used=int(Path('/sys/fs/cgroup/memory.current').read_text());disk=shutil.disk_usage('/workspace').free
assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30
save(O/'resource-observation.json',{'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host_available_bytes':mem['MemAvailable'],'cgroup_limit_bytes':limit,'cgroup_current_bytes':used,'cgroup_available_bytes':limit-used,'disk_free_bytes':disk,'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False})
request.update(values);request['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):request[k]=True
assert len(request)==15 and request['proof_acceptance']is False and request['full_port_complete']is False
issued=save(C/'persistent-string-promotion-gate-materialization-root-request-v1.json',request)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None;argv[-1]=issued['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':16000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_request':issued,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':issued,'arguments':arguments},sort_keys=True))
