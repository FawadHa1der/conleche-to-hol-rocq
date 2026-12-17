"""Compare the target planner and full planner on saved source selections."""
from pathlib import Path
import json
import sys
import time

here = Path(__file__).resolve().parent
cloud = here.parents[1]
sys.path.insert(0, str(cloud))
import rocq_group_report as group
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


prior, base, raw = 'agua-worker-list-stores-v2', 'agua-worker-publications-report-v1', 'agua-worker-pi-scratch-v1'
for name, pin in [(prior, '4b0cc276acb780140fedb463f591a26e300d2c473dfae482ba341d405354bf75'),
                  (base, '63a160c3bddb4d5914b09278758ce45b64e733b907ce7a5434858d05846a6a25'),
                  (raw, '2abd0dca113e856bb22b788e118b708240d801b22336d8fbe36d736f967bce46')]:
    need(digest((here.parent / name / 'delta.json').read_bytes()) == pin, 'changed plan ' + name)
compiled = json.loads(saved(prior))
initial = json.loads(saved(base))
trial = saved(raw)
previous = json.loads(trial)
for before, after in [(compiled, initial), (initial, previous)]:
    need(before['targets'] == after['targets'][:len(before['targets'])]
         and before['order'] == after['order'][:len(before['order'])]
         and all(after['modules'][k] == v for k, v in before['modules'].items()), 'source selection drift')

keep = ["AguaLPendingPromoteCopy",
        "AguaLPendingTempListPiScratch",
        "AguaLPendingIwPrefix",
        "AguaLPendingIwWrites",
        "AguaLPendingIwVectors",
        "AguaLPendingIwCalls",
        "AguaLPendingIwPlan",
        "AguaLPendingIwFixed",
        "AguaLPendingBlockPairing"]
target = 'AguaLListScratchAssumptions'
record = group.verify(raw, base, 'feb116010c32e9f2983e5ffcb5cfca955a6ca8c8', target, preserve=keep)
need((json.dumps(record, indent=2) + '\n').encode() == (here/'queries.json').read_bytes(),
     'query order, names or prefixes changed')
changed = list(record['queries'])
need(record['names'] == 81 and len(changed) == 44 and len(record['preserved']) == 9 and
     changed == [n for n in previous['order'] if n not in initial['modules'] and n not in keep],
     'group coverage drift')
sources, report = compare(trial, previous['targets'] + [target])
current = json.loads(sources[0])
entries = current['modules']
need(len(entries) == 6192 and current['order'] == previous['order'] + [target] and
     entries[target] == dict(path='rocq/' + target + '.v', imports=sorted(changed),
                             sha256=record['report_sha256']), 'unexpected selection')
for name, row in previous['modules'].items():
    if name in changed:
        sha = digest((group.ROOT/row['path']).read_bytes())
        need(entries[name] == dict(row, sha256=sha) and sha != row['sha256'], 'proof or import change')
    else:
        need(entries[name] == row, 'unexpected edit ' + name)
if sys.argv[1:] == ['--save']:
    with (here/'delta.json').open('xb') as stream:
        stream.write(encode(pack(shared, *sources)))
need(unpack(shared, json.loads((here/'delta.json').read_bytes())) == sources, 'changed plan or pins')
report.update(new_sources=sorted(entries.keys() - compiled['modules'].keys()),
              compiler_plan=len(compiled['modules']), queries=len(changed), names=record['names'],
              proof_acceptance=False, full_port_complete=False)
print(json.dumps(report, indent=2, sort_keys=True))
