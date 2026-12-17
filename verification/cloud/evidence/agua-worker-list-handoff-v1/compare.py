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


trial = saved('agua-worker-nstr-entry-v5')
roots_new = ['AguaLPendingTempListHandoff', 'AguaLPendingTempListTyped']
sources, report = compare(trial, roots_new)
need(saved(here.name) == sources[0], 'different plan')
modules = json.loads(sources[0])['modules']
known = json.loads(trial)['modules']
earlier = json.loads(saved('agua-worker-call-audit-v1'))['modules']
common = known.keys() & earlier.keys()
need(all(known[k] == earlier[k] for k in common), 'conflicting compiler origins')
from_trial = modules.keys() & known.keys()
from_audit = (modules.keys() - from_trial) & earlier.keys()
need(all(modules[k] == known[k] for k in from_trial)
     and all(modules[k] == earlier[k] for k in from_audit)
     and set(modules) - from_trial - from_audit == set(roots_new), 'different sources')
need(len(modules) == 6054 and len(from_trial) == 3886 and len(from_audit) == 2166,
     'unexpected selection')
report.update(compiler_plans=[len(from_trial), len(from_audit)],
              new_sources=roots_new, proof_acceptance=False, full_port_complete=False)
print(json.dumps(report, indent=2, sort_keys=True))
