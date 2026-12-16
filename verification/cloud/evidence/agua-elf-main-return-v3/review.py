from pathlib import Path
import hashlib,json,sys
from collections import Counter
root=Path(sys.argv[1]).resolve()
def read(p):return json.loads(p.read_bytes())
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
r=read(root/'result.json')
assert not r['full_port_complete'] and not r['proof_acceptance'] and r['compile_only'] and not r['recursive_kernel_checked']
plan=read(root/'source-plan.json')['modules']
order=read(root/'coqdep.json')['order']
assert set(order)==set(plan) and len(order)==len(plan)
failed=r['failed_modules']
blocked=r['blocked_modules']
ok=set(r['compiled_modules']+r['reused_modules'])
visited=len(ok)+len(failed)+len(blocked)
n=order[visited]
assert n=='AguaLELFOutput' and set(order[:visited])==ok|failed.keys()|blocked.keys()
assert list(failed)==['AguaLReasonWord'] and not blocked and r['status']=='failed'
assert ok=={p.stem for p in (root/'compiled').glob('*.json')}
def inspect(ref,name):
 assert ref in r['commands']
 p=Path(ref['receipt']);assert sha(p)==ref['receipt_sha256']
 d=read(p)
 assert d['command'][-1]==name+'.v' and not (root/(name+'.vo')).exists()
 for f,h in d['evidence_files'].items():assert sha(p.parent/f)==h
 for f,h in d['inputs'].items():assert sha(f)==h
 return d
first=inspect(failed['AguaLReasonWord'],'AguaLReasonWord')
assert first['status']=='command_failed' and first['exit_code']==1
ref=r['commands'][-1]
d=inspect(ref,n)
assert d['status']=='resource_stopped'
assert d['policy']['timeout_seconds']==300 and d['policy']['rss_cap_bytes']==4*1024**3
if d['failure']=='RuntimeError: wall time cap':assert d['elapsed_seconds']>=300
else: assert d['failure']=='RuntimeError: process-group RSS cap' and d['sampled_peak_group_rss_bytes']>4*1024**3
print(json.dumps(dict(total=len(plan),compiled=len(r['compiled_modules']),reused=len(r['reused_modules']),
  failed=failed,stopped=n,reason=d['failure'],elapsed=d['elapsed_seconds'],peak=d['sampled_peak_group_rss_bytes'],
  receipt_sha256=sha(ref["receipt"]),full_port_complete=False,proof_acceptance=False),indent=2,sort_keys=True))
