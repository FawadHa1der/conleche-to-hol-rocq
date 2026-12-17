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


previous = saved('agua-worker-call-audit-v1')
before = json.loads(previous)['modules']
worker = 'AguaLPendingTempRuleOrdered'
reader = 'X64DriverRomStringExit'
sources, report = compare(previous, [worker, reader])
selected = json.loads(sources[0])['modules']
new = set(selected) - before.keys()
unchanged = set(selected) & before.keys()
need(all(selected[n] == before[n] for n in unchanged), 'changed prior source')
expected = {'AguaLPendingTempRule' + n for n in ('Lookup', 'Rows', 'Scope', 'Sites', 'Path', 'Ordered')}
expected |= {'X64Internal' + n for n in ('Exit', 'Compiler', 'Image', 'Nstr')}
expected |= {'X64CheckerInternal', reader}
need(new == expected, 'unexpected additions')
report.update(known=len(unchanged), reparsed=sorted(new), proof_acceptance=False, full_port_complete=False)
delta = here / 'delta.json'
if sys.argv[1:] == ['--save']:
    with delta.open('xb') as out:
        out.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads(delta.read_bytes())) == sources, 'cannot reconstruct new selection')
print(json.dumps(report, indent=2, sort_keys=True))
