"""Compare the target planner and full planner on saved source selections."""
from pathlib import Path
import json
import sys
import time

here = Path(__file__).resolve().parent
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_incremental import need
from rocq_plan_delta import digest, encode, pack, unpack

native = Path('/workspace/.proof-native')
roots = [here.parent / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']
base = (here.parent / 'agua-elf-request-rows-v1/plan.json').read_bytes()
shared, _ = unpack(base, json.loads((here.parent / 'agua-output-report-v1/delta.json').read_bytes()))


def saved(name):
    raw, _ = unpack(shared, json.loads((here.parent / name / 'delta.json').read_bytes()))
    return raw


def compare(old, targets, changed):
    started = time.monotonic()
    new, pins = replan(old, digest(old), changed, extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


trial = saved('agua-worker-list-pi-v1')
prior = json.loads(saved('agua-worker-list-stores-v2'))
old = json.loads(trial)
report = 'AguaLListWorkerAssumptions'
changed = [n for n in old['order'] if n not in prior['modules']]
targets = old['targets'] + [report]
sources, summary = compare(trial, targets, changed)
result = json.loads(sources[0])
need(result['order'] == old['order'] + [report], 'order changed')
new = result['modules']
need(new[report]['imports'] == sorted(changed), 'wrong report imports')
for name, entry in old['modules'].items():
    if name in changed:
        need(new[name]['sha256'] != entry['sha256'] and
             new[name] == dict(entry, sha256=new[name]['sha256']), 'changed proof imports')
    else:
        need(prior['modules'][name] == new[name] == entry, 'changed compiler origin')
if sys.argv[1:] == ['--save']:
    with (here / 'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
summary.update(compiler_plan=len(new)-len(changed)-1, queries=len(changed),
               new_sources=changed + [report], proof_acceptance=False, full_port_complete=False)
print(json.dumps(summary, sort_keys=True, indent=2))
