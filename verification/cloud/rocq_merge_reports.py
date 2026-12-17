"""Join pending assumption-only commands without changing a proof or compiler import.

Run from the repository root. Use --stage once in an unused evidence directory.
Without it, regenerate both source plans and compare every saved byte.
"""
import argparse
from dataclasses import dataclass
import json

from rocq_dependencies import plan
from rocq_fixed_retry import replan
from rocq_group_report import NAME, ROOT, joint, need, report
from rocq_plan_delta import digest, encode, pack, unpack


@dataclass(frozen=True)
class Batch:
    name: str
    origin: str
    target: str
    files: int
    names: int
    drafts: tuple


BATCHES = {
    'x64': Batch('x64-rom-front-audit-v1', 'x64-rom-pair-report-v8',
                 'X64FrontAuditAssumptions', 74, 448, (
                     'x64-rom-list-call-v1', 'x64-rom-reserved-calls-v1',
                     'x64-rom-reserved-return-v1', 'x64-rom-front-pair-v1',
                     'x64-rom-front-slots-v1', 'x64-rom-front-decision-v1',
                     'x64-rom-all-pins-v1', 'x64-rom-install-fold-v1')),
    'worker': Batch('agua-worker-list-audit-v1', 'agua-worker-list-stores-v2',
                    'AguaLWorkerAuditAssumptions', 137, 393, (
                        'agua-worker-list-report-v1', 'agua-worker-publications-report-v1',
                        'agua-worker-scratch-report-v1', 'agua-worker-scratch-writes-v1',
                        'agua-worker-memo-start-v1')),
}


def combine(batch, original, origin, inputs):
    """Each input must have precisely the canonical shape of one report."""
    old = original['modules']
    need(NAME.fullmatch(batch.target) and batch.target not in old
         and all(old[n] == row for n, row in origin['modules'].items())
         and original['targets'][:len(origin['targets'])] == origin['targets'],
         'compiler origin changed')
    groups, queries = [], {}
    for record, data in inputs:
        joint.provisional(record)
        n, entries = record['report'], record['queries']
        need(n not in origin['modules'] and n in original['targets'] and n not in groups
             and old[n]['path'] == 'rocq/' + n + '.v'
             and data == report(entries) and digest(data) == old[n]['sha256'] == record['report_sha256']
             and set(entries) == set(old[n]['imports']) and len(entries) == record['files']
             and sum(map(len, entries.values())) == record['names'], 'wrong report ' + n)
        need(queries.keys().isdisjoint(entries), 'overlapping proof modules')
        groups.append(n)
        queries.update(entries)
    need(len(groups) == len(batch.drafts)
         and [n for n in original['targets'] if n in groups] == groups
         and not any(set(groups).intersection(row['imports']) for row in old.values()),
         'wrong order or imported report')
    targets = [n for n in original['targets'] if n not in groups] + [batch.target]
    names = [name for entries in queries.values() for name in entries]
    need(len(queries) == batch.files and len(names) == len(set(names)) == batch.names,
         'incomplete query inventory')
    data = report(queries)
    record = dict(report=batch.target, files=len(queries), names=len(names),
                  queries=queries, report_sha256=digest(data), **joint.FLAGS)
    return targets, data, record, groups


def compare(old, new, groups, expected, queries):
    """Old and new plans are separately validated by the standard planners."""
    target = queries['report']
    entries = new['modules']
    need(new['targets'] == expected and entries.keys() - old['modules'].keys() == {target}
         and old['modules'].keys() - entries.keys() == set(groups)
         and all(row == entries[n] for n, row in old['modules'].items() if n not in groups),
         'proof, dependency or target changed')
    need(entries[target]['sha256'] == queries['report_sha256']
         and entries[target]['path'] == 'rocq/' + target + '.v'
         and set(entries[target]['imports']) == queries['queries'].keys(), 'wrong merged source')


def write_or_check(path, data, stage):
    if stage:
        with path.open('xb') as out:
            out.write(data)
    need(path.resolve(strict=True) == path and path.read_bytes() == data, 'different ' + str(path))


def select(batch, stage=False):
    folder = joint.EVIDENCE / batch.name
    prior = batch.drafts[-1]
    origin = joint.project([batch.origin]).plan
    shared = joint.shared_plan()
    raw, _ = unpack(shared, joint.read(joint.EVIDENCE / prior / 'delta.json'))
    old = json.loads(raw)
    inputs = []
    for draft in batch.drafts:
        rec = joint.read(joint.EVIDENCE / draft / 'queries.json')
        need(NAME.fullmatch(rec['report']), 'invalid report name')
        source = ROOT / 'rocq' / (rec['report'] + '.v')
        need(source.resolve(strict=True) == source, 'aliased report')
        inputs.append((rec, source.read_bytes()))
    targets, data, queries, groups = combine(batch, old, origin, inputs)
    write_or_check(ROOT / 'rocq' / (batch.target + '.v'), data, stage)
    roots = [joint.EVIDENCE / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
             joint.BASE / 'linux-generated', joint.BASE / 'checker-byte-groups-v1',
             joint.BASE / 'checker-link-segments-v3']
    selected = replan(raw, digest(raw), [], extra_roots=roots, targets=targets)
    new = plan(targets, extra_roots=roots)
    entries = new['modules']
    need(selected == (encode(new), encode({n: r['sha256'] for n,r in entries.items()})),
         'targeted and full planning disagree')
    compare(old, new, groups, targets, queries)
    delta = pack(shared, *selected)
    need(unpack(shared, delta) == selected, 'plan round trip differs')
    write_or_check(folder / 'queries.json', (json.dumps(queries, indent=2)+'\n').encode(), stage)
    write_or_check(folder / 'delta.json', encode(delta), stage)
    return dict(prior=prior, prior_plan_sha256=digest(raw), prior_reports=groups,
                prior_sources=len(old['modules']), compiler_origin=batch.origin,
                compiler_plan=len(origin['modules']), source_hashes=len(entries),
                imports=sum(len(v['imports']) for v in entries.values()),
                new_sources=sorted(entries.keys()-origin['modules'].keys()),
                roots=targets, matched_plan_sha256=digest(selected[0]),
                matched_pins_sha256=digest(selected[1]), merged_sha256=digest(data),
                queries=queries['names'], files=queries['files'], **joint.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('family', choices=BATCHES)
    parser.add_argument('--stage', action='store_true')
    args = parser.parse_args()
    print(json.dumps(select(BATCHES[args.family], args.stage), indent=2))
