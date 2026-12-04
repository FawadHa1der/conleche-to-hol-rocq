"""Root serial launch of the already reviewed 628-module actual closure."""
from pathlib import Path
import datetime, hashlib, json, os, shutil, subprocess

ROOT=Path('/workspace/conleche-to-hol-rocq')
BASE=ROOT/'verification/cloud'
OUT=BASE/'evidence/name-physical-reflag-actual-launch-v1'
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(name,value):
    with (OUT/name).open('x') as f: json.dump(value,f,indent=2,sort_keys=True);f.write('\n')

launch=BASE/'name-physical-reflag-root-launch-plan-v1.json'
assert sha(launch)=='1314f1a66f7ffcd08723f43ced4f7f617572b60899ffd43b448157a67f638f93'
d=json.loads(launch.read_text()); argv=d['command_argv']
assert d['expected_request_sha256']=='83de3cab465599e3319eaeef1fa805a21e92556fb1daaf623167db1836edf951'
def arg(name):return Path(argv[argv.index(name)+1])
checked={str(launch):sha(launch)}
def check(p,h):
    assert sha(p)==h,str(p)
    checked[str(p)]=h
check(argv[1],d['driver_sha256'])
check(arg('--plan'),d['plan_sha256']);check(arg('--source-pins'),d['source_pins_sha256'])
check(arg('--partial-result'),d['partial_certificate_sha256'])
for name,h in [('linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'),('rocq_dependencies.py','e2edb01b96f53cdc9a9111367ea007a1b89ba282a8e94b59baebb14d6ee4145c'),('rocq_fresh.py','b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f')]:check(BASE/name,h)
for name,key in [('name-physical-reflag-root-source-review-v1.json','root_source_review_sha256'),('name-physical-reflag-launch-independent-review-v1.json','independent_launch_review_sha256')]:check(BASE/name,d[key])
plan=json.loads(arg('--plan').read_text());pins=json.loads(arg('--source-pins').read_text())
assert len(plan['modules'])==len(pins)==628
for module,row in plan['modules'].items():
    assert pins[module]==row['sha256'];check(row['path'],row['sha256'])
prior=Path('/workspace/.proof-native/linux-x64-decline-unified-v3/extension-result.json')
check(prior,'1ef44829529608bbe7241ecf904cca50c3b70638a0439081c97159e9a67e89b6')
kr=json.loads(prior.read_text())['kernel_receipt'];check(kr['receipt'],kr['receipt_sha256'])
leader=json.loads(Path(kr['receipt']).read_text())['leader']
collection=BASE/'evidence/x64-decline-unified-actual-launch-v3/outer-session-collection.json'
col=json.loads(collection.read_text())
outcome=json.loads((collection.parent/'outer-outcome.json').read_text());assert outcome['outer_exit_code']==0
check(collection,sha(collection))
scan={'started_utc':now(),'leader':leader,'observations':[],'members':[],'errors':[],'disappeared':[]}
for p in Path('/proc').iterdir():
    if not p.name.isdigit():continue
    try:
        raw=(p/'stat').read_text();fields=raw[raw.rindex(')')+2:].split()
        row={'pid':int(p.name),'pgrp':int(fields[2]),'start_ticks':int(fields[19]),'state':fields[0],'raw_stat':raw}
        scan['observations'].append(row)
        if row['pgrp']==leader['pgrp']:scan['members'].append(row)
    except FileNotFoundError:scan['disappeared'].append(int(p.name))
    except Exception as e:scan['errors'].append({'pid':int(p.name),'error':str(e)})
scan['finished_utc']=now();assert not scan['members'] and not scan['errors']
host={k:int(v.split()[0])*1024 for k,v in (line.split(':',1) for line in Path('/proc/meminfo').read_text().splitlines())}
current=int(Path('/sys/fs/cgroup/memory.current').read_text());limit=int(Path('/sys/fs/cgroup/memory.max').read_text())
head=min(host['MemAvailable'],limit-current);disk=shutil.disk_usage(ROOT).free
assert head>=11*1024**3;assert disk>=4*1024**3
build=arg('--build');log=Path('/workspace/.proof-native/cloud-bootstrap/name-physical-reflag-v1.log')
assert not build.exists() and not log.exists() and not OUT.exists()
OUT.mkdir()
save('preflight.json',{'schema':'name_physical_reflag_actual_launch_preflight_v1','recorded_utc':now(),'checked_inputs':checked,'source_modules':628,'prior_x64_kernel_group_scan':scan,'memory':{'host_available':host['MemAvailable'],'cgroup_current':current,'cgroup_limit':limit,'available_headroom':head,'required_headroom':11*1024**3},'disk_free_bytes':disk,'command_argv':argv,'proof_acceptance':False,'full_port_complete':False})
started=now()
with log.open('x') as f:rc=subprocess.call(argv,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
terminal={'schema':'name_physical_reflag_actual_outer_outcome_v1','started_utc':started,'finished_utc':now(),'outer_exit_code':rc,'command_argv':argv,'outer_log':str(log),'expected_request_sha256':d['expected_request_sha256'],'proof_acceptance':False,'full_port_complete':False}
save('outer-outcome.json',terminal);print(json.dumps(terminal),flush=True)
raise SystemExit(rc)
