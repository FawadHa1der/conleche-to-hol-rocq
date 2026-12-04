"""Root serial launch of the pinned con-agua default build and freshness phase."""
from pathlib import Path
import datetime, hashlib, json, os, shutil, subprocess
ROOT=Path('/workspace/conleche-to-hol-rocq'); BASE=ROOT/'verification/cloud'
OUT=BASE/'evidence/native-conagua-default-actual-launch-v1'
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
checked={}
def check(p,h):
    p=Path(p);assert sha(p)==h,str(p);checked[str(p)]=h
def save(n,d):
    with (OUT/n).open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
launch=BASE/'native-conagua-root-serial-launch-plan-v1.json'
check(launch,'5492e6f44d18e0959b1e969515677b8c9526f3818d791945b12d966fee660de1')
d=json.loads(launch.read_text());argv=d['command_argv']
for key in ('original_plan','source_review'):check(d[key]['path'],d[key]['sha256'])
for key in ('command_inputs_sha256','review_refs'):
    for p,h in d[key].items():check(p,h)
original=json.loads(Path(d['original_plan']['path']).read_text());phase=[p for p in original['phases'] if p['phase']=='conagua'];assert len(phase)==1 and phase[0]['command_argv']==argv
holbuild=Path('/workspace/.proof-native/hol-linux-static32-v1')
result=holbuild/'static32-result.json';check(result,'d8095cd7a238210092cd36dafdfa244d41bbceda491d1bbf38384f993ca9f389')
hol=json.loads(result.read_text());assert hol['status']=='fresh_static32_exact137_exports_and_state_extension_passed'
receipt=Path(hol['replay_attempt'])/'receipt.json';runtime=json.loads(receipt.read_text());assert runtime['exit_code']==0;check(receipt,sha(receipt));leader=runtime['leader']
collection=BASE/'evidence/hol-static32-actual-launch-v1/outer-session-collection.json'
c=json.loads(collection.read_text());assert c['tool_result']['exit_code']==0;check(collection,sha(collection))
scan={'started_utc':now(),'leader':leader,'observations':[],'members':[],'errors':[],'disappeared':[]}
for p in Path('/proc').iterdir():
    if not p.name.isdigit():continue
    try:
        raw=(p/'stat').read_text();f=raw[raw.rindex(')')+2:].split()
        row={'pid':int(p.name),'pgrp':int(f[2]),'start_ticks':int(f[19]),'state':f[0],'raw_stat':raw};scan['observations'].append(row)
        if row['pgrp']==leader['pgrp']:scan['members'].append(row)
    except FileNotFoundError:scan['disappeared'].append(int(p.name))
    except Exception as e:scan['errors'].append({'pid':int(p.name),'error':str(e)})
scan['finished_utc']=now();assert not scan['members'] and not scan['errors']
host={k:int(v.split()[0])*1024 for k,v in (line.split(':',1) for line in Path('/proc/meminfo').read_text().splitlines())}
current=int(Path('/sys/fs/cgroup/memory.current').read_text());limit=int(Path('/sys/fs/cgroup/memory.max').read_text());head=min(host['MemAvailable'],limit-current);disk=shutil.disk_usage(ROOT).free
assert head>=d['resource_policy']['minimum_admission_headroom_bytes'],('insufficient actual headroom',head)
assert disk>=d['resource_policy']['minimum_free_disk_bytes'],('insufficient free disk',disk)
for i,a in enumerate(argv):
    if a=='--output':assert not Path(argv[i+1]).exists(),argv[i+1]
evidence=Path(argv[argv.index('--evidence')+1]);assert not evidence.exists()
log=Path('/workspace/.proof-native/cloud-bootstrap/native-conagua-default-v1.log');assert not log.exists() and not OUT.exists();OUT.mkdir()
save('preflight.json',{'schema':'native_conagua_default_actual_launch_preflight_v1','recorded_utc':now(),'checked_inputs':checked,'original_second_phase_argv_identical':True,'prior_hol_runtime_group_scan':scan,'memory':{'host_available':host['MemAvailable'],'cgroup_current':current,'cgroup_limit':limit,'available_headroom':head,'required_headroom':d['resource_policy']['minimum_admission_headroom_bytes']},'disk_free_bytes':disk,'command_argv':argv,'proof_acceptance':False,'full_port_complete':False})
started=now()
with log.open('x') as f:rc=subprocess.call(argv,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
terminal={'schema':'native_conagua_default_actual_outer_outcome_v1','started_utc':started,'finished_utc':now(),'outer_exit_code':rc,'command_argv':argv,'outer_log':str(log),'proof_acceptance':False,'full_port_complete':False}
save('outer-outcome.json',terminal);print(json.dumps(terminal),flush=True);raise SystemExit(rc)
