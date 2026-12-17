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


def compare(name, old, targets):
    started = time.monotonic()
    new, pins = replan(old, digest(old), [], extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    print(json.dumps(dict(selection=name, roots=len(targets), source_hashes=full['module_count'],
                          reparsed=len(full['modules'].keys() - json.loads(old)['modules'].keys()),
                          imports=sum(len(row['imports']) for row in full['modules'].values()),
                          full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                          matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins),
                          proof_acceptance=False, full_port_complete=False), sort_keys=True), flush=True)
    return new, pins


# The worker handoff still has to compile. Keep the successful entry
# independently selectable and verify agreement for each shared row.
original = 'agua-worker-call-audit-v1'
compiled = 'agua-worker-nstr-entry-v5'
reader = 'x64-rom-eq-return-v3'
worker = 'agua-worker-list-handoff-v1'
sources = [json.loads(saved(name)) for name in (original, compiled, reader, worker)]
targets = [n for source in sources for n in source['targets']]
need(len(targets) == len(set(targets)) == 117, 'unexpected roots')
raw, pins = compare('combined', saved(original), targets)
entries = json.loads(raw)
order, merged = [], {}
for graph, count in zip(sources, (7186, 40, 7, 2), strict=True):
    addition = [n for n in graph['order'] if n not in merged]
    need(len(addition) == count and all(
         entries['modules'][n] == row for n, row in graph['modules'].items()), 'different source plan')
    merged.update(graph['modules'])
    order.extend(addition)
need(len(merged) == 7235 and entries['modules'] == merged and entries['order'] == order, 'wrong union')
if sys.argv[1:] == ['--save']:
    with (here/'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, raw, pins)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == (raw, pins), 'wrong delta')
