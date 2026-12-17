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
from rocq_plan_delta import digest, encode, unpack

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
    return new


previous = saved('agua-worker-reader-audit-v1')
worker, reader = 'AguaLPendingTempMemoOrdered', 'X64DriverRomStringCall'
targets = json.loads(previous)['targets'] + [worker, reader, 'AguaLPendingTempSliceOrdered', 'X64NumericInternalCall']
combined = compare('combined', previous, targets)
need(combined == saved(here.name), 'different saved selection')
origins = [json.loads(saved(n))['modules'] for n in
           ('agua-worker-reader-audit-v1', 'agua-worker-copy-loop-v4', 'x64-rom-copy-loop-v9',
            'agua-worker-copy-loop-v7', 'x64-rom-copy-loop-v10')]
remaining = dict(json.loads(combined)['modules'])
for source, count in zip(origins, (7117, 35, 30, 2, 2), strict=True):
    new = source.keys() & remaining.keys()
    need(len(new) == count and all(remaining[n] == source[n] for n in new), 'changed origin')
    for n in new:
        del remaining[n]
need(not remaining, 'uncovered module')
