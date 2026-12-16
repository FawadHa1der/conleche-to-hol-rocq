"""Read-only benchmark of receipt selection on a source plan with its original origins."""
import sys
import json
from pathlib import Path
from time import perf_counter as now
import importlib.util,hashlib,gc
import rocq_reuse_forecast as f

source=Path('/workspace/conleche-to-hol-rocq')
root=Path('/workspace/.proof-native')
work=root/(sys.argv[1] if len(sys.argv)>1 else 'agua-worker-core-local-v4')
version=json.loads((work/'identity.json').read_text())
normal=source/'verification/cloud/rocq_incremental.py'
spec=importlib.util.spec_from_file_location('baseline',normal)
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
new=f.inc
plan,pins=work/'source-plan.json',work/'source-pins.json'
directories=[Path(p['path']) for p in version['origins']]
prefix=Path(version['runtime']['OCAMLPATH']).parent
t=now()
parsed,digest=f.read_plan(plan,pins=pins)
tools=f.inventory(prefix)
print('preflight',now()-t,flush=True)
for run in (sys.argv[2] if len(sys.argv)>2 else 'ABBA'):
    gc.collect()
    inc=old if run=='A' else new
    f.inc=inc
    times={}
    class Bench(inc.Origins):
        def recheck(self):
            a=now(); super().recheck(); times['recheck']=now()-a
    start=now()
    origins=Bench(directories,*tools)
    start_forecast=now()
    outcome=f.forecast(parsed,origins,version['profile'],extra=(root,),root=source,details=True)
    elapsed=now()-start
    print(run, 'seconds',round(elapsed,3),'setup',round(start_forecast-start,3),'recheck',round(times['recheck'],3),
          'modules',outcome['modules'],outcome['selectable'],'tracked',len(origins.hashes),
          'choice hash',hashlib.sha256(json.dumps(outcome,sort_keys=True).encode()).hexdigest(),flush=True)
    current=(outcome,origins._resolved,origins.hashes)
    if 'expected' in globals():
        assert expected==current
    else:
        expected=current
    del origins
assert f.inventory(prefix)==tools
assert f.read_plan(plan,pins=pins)==(parsed,digest)
print('same forecast, tracked hashes, resolved reference paths and final inventory',flush=True)
