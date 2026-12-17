"""Verify the exact source projection. --planners also reads the generated source trees."""
import argparse
import json
from pathlib import Path
import sys
import time

HERE = Path(__file__).resolve().parent
CLOUD = HERE.parents[1]
sys.path.insert(0, str(CLOUD))
import rocq_group_report as group
from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_incremental import need
from rocq_joint_review import shared_plan
from rocq_plan_delta import digest, encode, unpack

COMMIT = 'e0292b3b290102870f5617c2506b4f060d754c89'
RAW = 'agua-worker-list-publications-v1'
BASE = 'agua-worker-pi-base-v1'
REPORT = 'AguaLListPublicationAssumptions'
UNCHANGED = 'AguaLListWorkerAssumptions'
REFLAG = 'AguaLArenaStoreReflag'


def check(planners):
    shared = shared_plan()

    def saved(name, pin):
        raw = (HERE.parent / name / 'delta.json').read_bytes()
        need(digest(raw) == pin, 'unexpected provisional plan ' + name)
        return json.loads(unpack(shared, json.loads(raw))[0])

    compiled = saved('agua-worker-list-stores-v2', '4b0cc276acb780140fedb463f591a26e300d2c473dfae482ba341d405354bf75')
    prior = saved('agua-worker-list-report-v1', '9bc410332cdb0e86a4ff17352675575416f83cf3f4a2180748874ddaf15076c9')
    base = saved(BASE, '88b46b0385fedd34adcf6a5884751753ab2304237886cc27c459084574832959')
    pi = saved('agua-worker-pi-leaves-v1', 'c2cfe64fea14402244108318588a611c185862619dc03d7f8ff49e85f8ef5d3d')
    previous = saved(RAW, '932a79feaa1616d5f24516ecf58064e873d3cf5ff32866f86d16eeaed058406a')
    current = saved(HERE.name, '63a160c3bddb4d5914b09278758ce45b64e733b907ce7a5434858d05846a6a25')
    for a, b in ((compiled, prior), (prior, pi), (pi, previous)):
        need(a['targets'] == b['targets'][:len(a['targets'])]
             and a['order'] == b['order'][:len(a['order'])]
             and all(b['modules'][k] == v for k, v in a['modules'].items()), 'selection drift')
    need(base == dict(prior, order=prior['order'] + [REFLAG], targets=prior['targets'] + [REFLAG],
                      module_count=6104, modules={**prior['modules'], REFLAG: pi['modules'][REFLAG]}),
         'exclusion plan must retain exactly the earlier selection and reflag')
    for name in [REFLAG, UNCHANGED]:
        row = base['modules'][name]
        need(digest((group.ROOT / row['path']).read_bytes()) == row['sha256'], 'changed ' + name)
    queries = group.verify(RAW, BASE, COMMIT, REPORT)
    need((HERE / 'queries.json').read_bytes() == (json.dumps(queries, indent=2) + '\n').encode(),
         'changed names, order or proof prefixes')
    changed = list(queries['queries'])
    entries = current['modules']
    need(len(changed) == 33 and len(set(changed) & pi['modules'].keys()) == 12
         and queries['names'] == 77 and len(entries) == 6138
         and changed == [k for k in previous['order'] if k not in base['modules']]
         and current['order'] == previous['order'] + [REPORT]
         and current['targets'] == previous['targets'] + [REPORT]
         and entries[REPORT] == dict(path='rocq/' + REPORT + '.v', imports=sorted(changed),
                                    sha256=queries['report_sha256']), 'wrong report or selection')
    for name, old in previous['modules'].items():
        if name in changed:
            value = digest((group.ROOT / old['path']).read_bytes())
            need(entries[name] == dict(old, sha256=value) and value != old['sha256'], 'changed proof imports')
        else:
            need(entries[name] == base['modules'][name] == old, 'changed retained input')
    sources = encode(current), encode({n: v['sha256'] for n, v in entries.items()})
    summary = dict(roots=current['targets'], source_hashes=len(entries),
                   imports=sum(len(v['imports']) for v in entries.values()),
                   matched_plan_sha256=digest(sources[0]), matched_pins_sha256=digest(sources[1]),
                   compiler_plan=len(compiled['modules']), queries=len(changed), names=queries['names'],
                   new_sources=sorted(entries.keys() - compiled['modules'].keys()),
                   compared_planners=planners, proof_acceptance=False, full_port_complete=False)
    if planners:
        native = Path('/workspace/.proof-native')
        roots = [HERE.parent / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
                 native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']
        raw = encode(previous)
        started = time.monotonic()
        generated = replan(raw, digest(raw), changed, extra_roots=roots, targets=current['targets'])
        middle = time.monotonic()
        full = plan(current['targets'], extra_roots=roots)
        want = encode(full), encode({n: row['sha256'] for n, row in full['modules'].items()})
        need(sources == generated == want, 'different full or incremental traversal')
        summary.update(full_seconds=round(time.monotonic()-middle, 4), retry_seconds=round(middle-started, 4))
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--planners', action='store_true')
    print(json.dumps(check(parser.parse_args().planners), sort_keys=True, indent=2))
