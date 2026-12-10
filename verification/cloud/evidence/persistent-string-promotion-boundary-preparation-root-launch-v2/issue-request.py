import datetime, hashlib, json, os, pathlib, shlex, shutil
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v2';O=E/'persistent-string-promotion-boundary-preparation-root-launch-v2'
def read(p,d):
    raw=p.read_bytes();assert hashlib.sha256(raw).hexdigest()==d;return json.loads(raw)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
template=read(H/'root-request-template.json','6cb15593231ffeb87bcbe95fd851d6c3b39b98da928fa6fa8e97f8ccef62db2c')
command=read(H/'command-template.json','c91ed3c5c1d4d03373195e6d8fca79a5d19cedce9649bd1086a60dd3789311f7')
review=read(C/'persistent-string-promotion-boundary-preparation-root-source-review-v2.json','8cb3c4cafcc9e44c9ec4d5fc65cfd9650d1074e0068fdf1bd0bb6dcc11bdbf8f')
assert review['source_review_passed']is True and review['blocking_findings']==[]
for p in [E/'persistent-string-promotion-boundary-preparation-v2',E/'persistent-string-promotion-boundary-bindings-v8']:
    assert not p.exists() and not p.is_symlink(),str(p)
mem={line.split(':')[0]:int(line.split()[1])*1024 for line in pathlib.Path('/proc/meminfo').read_text().splitlines()}
limit=int(pathlib.Path('/sys/fs/cgroup/memory.max').read_text());used=int(pathlib.Path('/sys/fs/cgroup/memory.current').read_text());disk=shutil.disk_usage('/workspace').free
resource={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host_available_bytes':mem['MemAvailable'],'host_total_bytes':mem['MemTotal'],'cgroup_limit_bytes':limit,'cgroup_current_bytes':used,'cgroup_available_bytes':limit-used,'disk_free_bytes':disk,'swap_total_bytes':mem['SwapTotal'],'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False}
assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30
save(O/'resource-observation.json',resource)
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
template['runner_root_source_review']['sha256']='8cb3c4cafcc9e44c9ec4d5fc65cfd9650d1074e0068fdf1bd0bb6dcc11bdbf8f'
assert len(template)==10
request=save(C/'persistent-string-promotion-boundary-preparation-root-disposition-v2.json',template)
argv=command['argv'];assert len(argv)==9 and argv[-1]is None;argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'arguments':args},sort_keys=True))
