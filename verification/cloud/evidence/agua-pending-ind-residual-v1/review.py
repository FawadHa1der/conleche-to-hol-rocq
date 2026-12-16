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
assert len(ok)+len(failed)+len(blocked)==len(order)
assert ok|failed.keys()|blocked.keys()==set(order)
assert ok=={p.stem for p in (root/'compiled').glob('*.json')}
bad={}
for n in order:
 miss=[k for k in plan[n]['imports'] if k in bad]
 if miss:
  assert miss==blocked[n]
  bad[n]=set().union(*(bad[k] for k in miss))
 elif n in failed:
  bad[n]={n}
  ref=failed[n]
  assert ref in r['commands']
  path=Path(ref['receipt'])
  assert sha(path)==ref['receipt_sha256']
  d=read(path)
  assert d['status']=='command_failed' and d['exit_code']==1
  assert d['command'][-1]==n+'.v'
  assert not (root/(n+'.vo')).exists() and not d.get('outputs')
  for p,h in d['evidence_files'].items():assert sha(path.parent/p)==h
  for p,h in d['inputs'].items():assert sha(p)==h
 else: assert n in ok
assert r['status']==('failed' if failed else 'compiled_diagnostic_not_kernel_checked')
print(json.dumps(dict(total=len(plan),compiled=len(r['compiled_modules']),reused=len(r['reused_modules']),
  failed={k:v['receipt_sha256'] for k,v in failed.items()},blocked_by={k:sorted(bad[k]) for k in blocked},
  target_compiled={k:k in ok for k in read(root/'source-plan.json')['targets']},
  full_port_complete=False,proof_acceptance=False),indent=2,sort_keys=True))
