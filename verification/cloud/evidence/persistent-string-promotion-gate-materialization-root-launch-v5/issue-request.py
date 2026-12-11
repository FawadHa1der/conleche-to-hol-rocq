"""Root one-shot gate-writer authorization after actual independent terminal acceptance."""
import datetime,hashlib,json,os,re,shlex,shutil,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-gate-materialization-source-v2';O=E/'persistent-string-promotion-gate-materialization-root-launch-v5'
def doc(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,v):
    raw=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
def ref(p,d):return {'path':str(p),'sha256':d}
assert len(sys.argv)==6,'capsule SHA, report SHA, boundary acceptance SHA, capsule input count, capsule input stat bytes required'
capsule_sha,report_sha,boundary_sha,count_text,bytes_text=sys.argv[1:]
assert all(re.fullmatch('[0-9a-f]{64}',v)for v in (capsule_sha,report_sha,boundary_sha))
assert re.fullmatch('[1-9][0-9]*',count_text)and re.fullmatch('[1-9][0-9]*',bytes_text)
expected_count,expected_bytes=int(count_text),int(bytes_text)
assert expected_count<=8190 and expected_bytes<=2*2**30
request=doc(H/'root-request-template.json','911b0469c703a38c0083bbbb8232dda0b8d8c4bd510cb305b033d412efd536c4')
command=doc(H/'command-template.json','684118edf1a7255c7690985705607b7fedd99fa1b4924597bca9bdf467c24d82')
values={'root_source_review':ref(C/'persistent-string-promotion-gate-materialization-root-source-review-v2.json','cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d'),'capsule':ref(C/'persistent-string-promotion-final-boundary-review-root-capsule-v5.json',capsule_sha),'independent_boundary_review':ref(E/'persistent-string-promotion-final-boundary-review-v5/independent-final-boundary-review.json',report_sha),'preparation_root_acceptance':ref(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json','3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1'),'boundary_root_acceptance':ref(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json',boundary_sha)}
records={k:doc(Path(v['path']),v['sha256'])for k,v in values.items()}
assert records['root_source_review']['source_review_passed']is True and records['root_source_review']['blocking_findings']==[]
assert records['preparation_root_acceptance']['actual_full_preparation_accepted']is True and records['boundary_root_acceptance']['actual_boundary_terminal_accepted']is True
assert records['boundary_root_acceptance']['capsule']==values['capsule']and records['boundary_root_acceptance']['independent_boundary_review']==values['independent_boundary_review']
assert records['independent_boundary_review']['actual_boundary_review_passed']is True and records['independent_boundary_review']['blocking_findings']==[]
assert records['independent_boundary_review']['checked_files']=={**records['capsule']['input_refs'],values['capsule']['path']:values['capsule']['sha256']}
capsule_inputs=records['capsule']['input_refs']
assert len(capsule_inputs)==expected_count
stat_bytes=0
for p in capsule_inputs:
    path=Path(p);st=path.lstat()
    assert stat.S_ISREG(st.st_mode)and st.st_nlink==1 and str(path.resolve(strict=True))==p and 0<=st.st_size<=256*2**20
    stat_bytes+=st.st_size
assert stat_bytes==expected_bytes
capsule_bytes=Path(values['capsule']['path']).stat().st_size
report_bytes=Path(values['independent_boundary_review']['path']).stat().st_size
assert expected_bytes+capsule_bytes+report_bytes<=2*2**30
save(O/'parameter-binding.json',{'schema':'persistent_string_promotion_v5_root_writer_parameter_binding_v1','capsule':values['capsule'],'report':values['independent_boundary_review'],'boundary_root_acceptance':values['boundary_root_acceptance'],'capsule_input_count':expected_count,'capsule_input_stat_bytes':expected_bytes,'boundary_input_count':expected_count+1,'boundary_input_stat_bytes':expected_bytes+capsule_bytes,'writer_input_count':expected_count+2,'writer_input_stat_bytes':expected_bytes+capsule_bytes+report_bytes,'payload_hashes_rechecked_by_this_helper':False,'actual_writer_executed':False,'proof_acceptance':False,'full_port_complete':False})
for p in (E/'persistent-string-promotion-gate-materialization-v5',E/'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json',C/'persistent-string-promotion-gate-materialization-root-request-v5.json'):
    assert not p.exists()and not p.is_symlink()
mem={line.split(':')[0]:int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines()};limit=int(Path('/sys/fs/cgroup/memory.max').read_text());used=int(Path('/sys/fs/cgroup/memory.current').read_text());disk=shutil.disk_usage('/workspace').free
assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30
save(O/'resource-observation.json',{'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host_available_bytes':mem['MemAvailable'],'cgroup_limit_bytes':limit,'cgroup_current_bytes':used,'cgroup_available_bytes':limit-used,'disk_free_bytes':disk,'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False})
request.update(values);request['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
for k in ('one_shot','serial_slot_assigned','no_intervening_command_jobs','late_gate_utc_after_capture_authorized'):request[k]=True
assert len(request)==15 and request['proof_acceptance']is False and request['full_port_complete']is False
issued=save(C/'persistent-string-promotion-gate-materialization-root-request-v5.json',request)
argv=list(command['argv']);assert len(argv)==9 and argv[-1]is None;argv[-1]=issued['sha256']
arguments={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':16000}
save(O/'command-request.json',{'tool':'exec_command','arguments':arguments,'root_request':issued,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':issued,'arguments':arguments},sort_keys=True))
