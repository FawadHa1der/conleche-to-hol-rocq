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


def compare(old, targets):
    started = time.monotonic()
    new, pins = replan(old, digest(old), [], extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))



from check_rule_histories import UNIT, reconstruct
from rocq_incremental import closure

old = saved('agua-worker-rules-audit-v5')
need(digest(old) == '94ca9f1a021c891f643727567929ab43560ea1a0c0652e1c74133ba3a4a1eb7f', 'predecessor')
before = json.loads(old)
trial, info = compare(old, before['targets']+[UNIT])
after = json.loads(trial[0])
modules = after['modules']
need(len(before['targets']) == 24 and len(modules) == 6346 and
     all(modules[n] == v for n, v in before['modules'].items()) and
     set(modules) - before['modules'].keys() == {UNIT}, 'selection')
record = reconstruct((here / 'originals.json').read_bytes(), Path(modules[UNIT]['path']).read_bytes())
need(record['candidate_sha256'] == modules[UNIT]['sha256'] and
     record['require_conleche'] == modules[UNIT]['imports'], 'history data')
need(len(closure(modules, [UNIT])) == 6220, 'dependency closure')
need(len(record['grouped_queries']) == 44 and record['original_queries'] == 27, 'query roster')
delta = encode(pack(shared, *trial))
if '--stage' in sys.argv:
    with (here/'delta.json').open('xb') as f:
        f.write(delta)
need((here / 'delta.json').read_bytes() == delta, 'repacked plan')
info.update(grouped=44, prior_queries=27, predecessor_modules=6345, proof_acceptance=False, full_port_complete=False)
print(json.dumps(info,indent=2))
