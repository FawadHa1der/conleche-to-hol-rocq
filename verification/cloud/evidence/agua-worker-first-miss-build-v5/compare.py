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
    new, pins = replan(old, digest(old), edits, extra_roots=roots, targets=targets)
    middle = time.monotonic()
    full = plan(targets, extra_roots=roots)
    want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
    end = time.monotonic()
    need((new, pins) == want, 'new planner differs from full traversal')
    return (new, pins), dict(roots=targets, source_hashes=full['module_count'],
                             imports=sum(len(row['imports']) for row in full['modules'].values()),
                             full_seconds=round(end-middle, 4), retry_seconds=round(middle-started, 4),
                             matched_plan_sha256=digest(new), matched_pins_sha256=digest(pins))


import re
from rocq_joint_review import project, FLAGS

previous = 'agua-worker-first-miss-build-v4'
completed = 'x64-reply-trace-v4'
old = saved(previous)
need(digest(old) == '7bd659f973a1863af98bd2e42fab8ec8041b73de4ae39b43efc1c04717ee1356', 'old selection')
ready = saved(completed)
need(digest(ready) == '8a824bda3a112d448c7218a88f51de1352736e76c3970afbd2449bedfb226d15', 'x64 selection')
before = json.loads(old)
part = json.loads(ready)
need(len(before['targets']) == 80 and before['targets'][-6:] == part['targets'] and
     len(part['modules']) == 1881 and len(before['modules']) == 6791, 'selection size')
edits = ['X64ReplyFinish','X64ReplyDone','X64ReplyRoute','X64DriverNumericAligned','X64SeqReturn']
need({n for n,v in part['modules'].items() if before['modules'][n] != v} == set(edits), 'x64 edits')
for name in edits:
    row = before['modules'][name]
    row['sha256'] = part['modules'][name]['sha256']
    need(row == part['modules'][name], 'changed imports or path')
trial, info = compare(old, before['targets'])
need(json.loads(trial[0]) == before, 'other graph change')
delta = encode(pack(shared, *trial))
if sys.argv[1:] == ['--stage']:
    with (here/'delta.json').open('xb') as out:
        out.write(delta)
need((here/'delta.json').read_bytes() == delta, 'wrong compiler selection')
origins = ['agua-worker-call-audit-v1', 'agua-worker-nstr-entry-v5', 'x64-rom-eq-return-v3']
prior = project(origins + [previous])
joint = project(origins + [here.name])
need(prior.info['closure_sha256'] == 'bd8c278bcfdfe2c702ac00777912508f479aaf88903be18b92544d08dda5ed46',
     'initial joint plan')
for name in edits:
    prior.plan['modules'][name]['sha256'] = before['modules'][name]['sha256']
need(prior.plan == joint.plan, 'joint plan drift')
info.update(edits=edits, joint={key:joint.info[key] for key in
                             ['modules','targets','imports','kernel_inputs','closure_sha256']}, **FLAGS)
print(json.dumps(info,indent=2))
