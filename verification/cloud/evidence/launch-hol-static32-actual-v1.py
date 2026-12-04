"""Root serial execution of the frozen static32 launch and auditor gate."""
from pathlib import Path
import datetime, hashlib, json, os, shutil, subprocess
ROOT=Path('/workspace/conleche-to-hol-rocq'); BASE=ROOT/'verification/cloud'
OUT=BASE/'evidence/hol-static32-actual-launch-v1'
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
checked={}
def check(p,h):
    p=Path(p);assert sha(p)==h,str(p);checked[str(p)]=h
def save(n,d):
    with (OUT/n).open('x') as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
gate=BASE/'static32-root-execution-gate-v1.json'
check(gate,'69d07734dddf15e6f0dbb51093a87caecd16ec7627ccdceb04b31087ac35d968')
g=json.loads(gate.read_text())
for n,h in g['bound_files_sha256'].items():check(BASE/n,h)
d=json.loads((BASE/'static32-root-launch-plan-v1.json').read_text());argv=d['command_argv']
plan=json.loads((BASE/'static32-linux-plan-v1.json').read_text())
for n,h in plan['source_and_helper_pins'].items():
    p=Path(n);check(p if p.is_absolute() else ROOT/p,h)
for r in plan['source_units']:check(ROOT/r['source'],r['sha256'])
assert len(plan['source_units'])==32 and plan['expected_export_count']==137
prior=Path('/workspace/.proof-native/linux-name-promotion-reflag-v1/evidence/20261204T061437-250a0787dcbc4af7bfaccc621024116e/receipt.json')
check(prior,'f551ee12c696cf62269fff2a08baac02f15078b592686e7507bed8046dbaa5eb')
leader=json.loads(prior.read_text())['leader']
collection=BASE/'evidence/name-physical-reflag-actual-launch-v1/outer-session-collection.json'
c=json.loads(collection.read_text());assert c['tool_result']['exit_code']==1;check(collection,sha(collection))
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
assert head>=8*1024**3 and disk>=2*1024**3
for flag in ('--build-dir','--evidence'):assert not Path(argv[argv.index(flag)+1]).exists()
log=Path('/workspace/.proof-native/cloud-bootstrap/hol-static32-v1.log');assert not log.exists() and not OUT.exists();OUT.mkdir()
save('preflight.json',{'schema':'hol_static32_actual_launch_preflight_v1','recorded_utc':now(),'checked_inputs':checked,'source_units':32,'expected_exports':137,'prior_pool_compiler_group_scan':scan,'memory':{'host_available':host['MemAvailable'],'cgroup_current':current,'cgroup_limit':limit,'available_headroom':head,'required_headroom':8*1024**3},'disk_free_bytes':disk,'command_argv':argv,'proof_acceptance':False,'full_port_complete':False})
started=now()
with log.open('x') as f:rc=subprocess.call(argv,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
terminal={'schema':'hol_static32_actual_outer_outcome_v1','started_utc':started,'finished_utc':now(),'outer_exit_code':rc,'command_argv':argv,'outer_log':str(log),'proof_acceptance':False,'full_port_complete':False}
save('outer-outcome.json',terminal);print(json.dumps(terminal),flush=True);raise SystemExit(rc)
