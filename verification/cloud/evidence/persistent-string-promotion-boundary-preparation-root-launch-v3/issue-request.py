import datetime, hashlib, json, os, pathlib, shlex, shutil
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v3';O=E/'persistent-string-promotion-boundary-preparation-root-launch-v3'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-request-template.json','fd3f93ad79d540018d147e29bb8fb9a091395799f29999d2b0bbcf2baead963d')
command=read(H/'command-template.json','800e4bd4fd323bfe2be03d92981bac261e23dc9c08bb39066bd6790cdea0573e')
review=read(C/'persistent-string-promotion-boundary-preparation-root-source-review-v3.json','14bfa5cb5956df7b4c29a4278b3bb261054038d57153974d06c5a1791cc85d54')
assert review['source_review_passed']is True and review['blocking_findings']==[]
for p in [E/'persistent-string-promotion-boundary-preparation-v3',E/'persistent-string-promotion-boundary-bindings-v9']:
    assert not p.exists() and not p.is_symlink(),str(p)
mem={line.split(':')[0]:int(line.split()[1])*1024 for line in pathlib.Path('/proc/meminfo').read_text().splitlines()}
limit=int(pathlib.Path('/sys/fs/cgroup/memory.max').read_text());used=int(pathlib.Path('/sys/fs/cgroup/memory.current').read_text());disk=shutil.disk_usage('/workspace').free
resource={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host_available_bytes':mem['MemAvailable'],'host_total_bytes':mem['MemTotal'],'cgroup_limit_bytes':limit,'cgroup_current_bytes':used,'cgroup_available_bytes':limit-used,'disk_free_bytes':disk,'swap_total_bytes':mem['SwapTotal'],'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False}
assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30
save(O/'resource-observation.json',resource)
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
template['runner_root_source_review']['sha256']='14bfa5cb5956df7b4c29a4278b3bb261054038d57153974d06c5a1791cc85d54'
assert len(template)==10
request=save(C/'persistent-string-promotion-boundary-preparation-root-disposition-v3.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None;argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
