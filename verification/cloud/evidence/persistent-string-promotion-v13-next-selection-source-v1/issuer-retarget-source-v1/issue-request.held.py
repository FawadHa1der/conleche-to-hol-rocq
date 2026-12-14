"""Issue a fresh root capture request from the cleared, independent template."""
import argparse,datetime,hashlib,json,os,shlex,shutil
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--root-source-review-sha256',required=True);a=p.parse_args()
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-boundary-preparation-source-v10';O=E/'persistent-string-promotion-boundary-preparation-root-launch-v11'
def read(path,sha):
 raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==sha,str(path);return json.loads(raw)
def save(path,value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with path.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())
 return {'path':str(path),'sha256':hashlib.sha256(raw).hexdigest()}
review_path=C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'
review=read(review_path,a.root_source_review_sha256)
assert review['issuer']=='root' and review['source_review_passed']is True and review['blocking_findings']==[]
assert review['execution_authorization']is review['proof_acceptance']is review['full_port_complete']is False
template=read(H/'root-request-template.json',review['checked_files'][str(H/'root-request-template.json')])
command_ref=review['command_template']
assert review['checked_files'][command_ref['path']]==command_ref['sha256']
command=read(Path(command_ref['path']),command_ref['sha256'])
assert len(template)==10 and template['issued_utc']is None
assert template['runner_root_source_review']=={'path':str(review_path),'sha256':None}
request_path=C/'persistent-string-promotion-boundary-preparation-root-disposition-v11.json'
argv=command['argv'];assert len(argv)==9 and argv[-1]is None and command['root_request_path']==str(request_path)
assert argv[5]==template['source']['path'] and argv[6]==argv[7]==template['source']['sha256']
for path in [E/'persistent-string-promotion-boundary-preparation-v11',E/'persistent-string-promotion-boundary-bindings-v10']:
 assert not path.exists() and not path.is_symlink(),str(path)
mem={line.split(':')[0]:int(line.split()[1])*1024 for line in Path('/proc/meminfo').read_text().splitlines()}
limit=int(Path('/sys/fs/cgroup/memory.max').read_text());used=int(Path('/sys/fs/cgroup/memory.current').read_text());disk=shutil.disk_usage('/workspace').free
resource={'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'host_available_bytes':mem['MemAvailable'],'host_total_bytes':mem['MemTotal'],
 'cgroup_limit_bytes':limit,'cgroup_current_bytes':used,'cgroup_available_bytes':limit-used,'disk_free_bytes':disk,'swap_total_bytes':mem['SwapTotal'],
 'compiler_admission':False,'proof_acceptance':False,'full_port_complete':False}
assert min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30
save(O/'resource-observation.json',resource)
template['issued_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat();template['runner_root_source_review']['sha256']=a.root_source_review_sha256
request=save(request_path,template)
argv[-1]=request['sha256']
args={'cmd':shlex.join(argv),'workdir':str(R),'yield_time_ms':1000,'max_output_tokens':12000}
save(O/'command-request.json',{'tool':'exec_command','arguments':args,'root_request':request,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'root_request':request,'command_request_path':str(O/'command-request.json'),'resource':resource,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
