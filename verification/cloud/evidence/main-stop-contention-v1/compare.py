"""Check source preservation and compare a full plan with the incremental one."""
from pathlib import Path
import json
import re
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from rocq_dependencies import plan, uncomment
from rocq_fixed_retry import replan
from rocq_incremental import need
from rocq_plan_delta import digest, encode, pack, unpack

base = (here.parent / 'main-stop-acquired-v4/plan.json').read_bytes()
prior_sha = '931737068a179bb5f68511f0652d3b6a399c5fa75a9467154ab94aba72aef1d9'
need(digest(base) == prior_sha, 'original plan')
old = json.loads(base)
targets = old['targets'] + ['SourceParallelWorkerStopPop']
full = plan(targets)
sources = replan(base, prior_sha, [], targets=targets)
modules = full['modules']
need(sources == (encode(full), encode({n: m['sha256'] for n, m in modules.items()})), 'plans')
need(len(modules) == 1747 and len(targets) == 28 and
     all(modules[n] == v for n,v in old['modules'].items()), 'changed predecessor')
names = ['SourceParallelWorkerStop'+s for s in ('Ticks', 'CountRelease', 'Contention', 'Pop')]
need(set(modules) - old['modules'].keys() == set(names), 'unexpected dependency')
queries, count = [], 0
for n in names:
    src = uncomment(Path(modules[n]['path']).read_text())
    need(not re.search(r'\b(Admitted|Axiom|Parameter|Hypothesis|Abort|admit|vm_cast_no_check|native_cast_no_check)\b', src), n)
    need(src.count('Qed.') == src.count('Proof.') == len(re.findall(r'^(?:Lemma|Theorem) \w+',src,re.M)), n)
    count += src.count('Qed.')
    queries.extend(re.findall(r'^Print Assumptions (\w+\.\w+)\.$',src,re.M))
need(queries == [n+'.'+name for n,name in zip([*names[:3], names[2], names[3]],
    ['lift_ticks', 'idle_owner','stop_enabled','initialized','criterion'])], 'queries')
delta = pack(base, *sources)
if sys.argv[1:] == ['--save']:
    with (here/'delta.json').open('xb') as f:
        f.write(encode(delta))
need(unpack(base,json.loads((here/'delta.json').read_bytes())) == sources, 'saved delta')
print(json.dumps(dict(targets=targets, modules=len(modules), prior=len(old['modules']),
                      imports=sum(len(r['imports']) for r in modules.values()),
                      proof_blocks=count, queries=queries, plan_sha256=digest(sources[0]),
                      pins_sha256=digest(sources[1]), proof_acceptance=False,
                      full_port_complete=False), indent=2))
