"""Verify the 12 capacity groups and all three additional pin and bank commands."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / 'agua-worker-capacity-build-v1'
sys.path.insert(0, str(HERE.parents[1]))
from rocq_joint_review import BASE, digest, encode, need, pinned, provisional, read, sha

sys.path.insert(0, str(PREVIOUS))
import reports

DIRECT = ('AguaLPendingRuleCopies', 'AguaLPendingRuleBanks')
COMBINED = 'X64AlignedPinsAssumptions'


def extend(previous, groups, manifest):
    provisional(manifest)
    need(list(groups)[:2] == list(DIRECT) and len(groups) == 6
         and [len(groups[key]) for key in DIRECT] == [25, 23], 'worker queries')
    paired = {key: group for key, group in groups.items() if key not in DIRECT}
    source = reports.report(paired)
    need(manifest['report'] == COMBINED and manifest['files'] == len(paired)
         and manifest['queries'] == paired and list(manifest['queries']) == list(paired)
         and digest(source) == manifest['report_sha256']
         and (HERE.parents[3] / 'rocq' / (COMBINED + '.v')).read_bytes() == source,
         'numeric pin queries')
    combined = [q for group in paired.values() for q in group]
    need(len(combined) == manifest['names'] == 52, 'numeric pin count')
    extra = {key: groups[key] for key in DIRECT}
    extra[COMBINED] = combined
    for key, group in groups.items():
        need(all(q.startswith('ConLeche.' + key + '.' + key + '.') for q in group),
             'wrong module for query')
    for key, group in extra.items():
        data = (HERE.parents[3] / 'rocq' / (key + '.v')).read_bytes()
        query, = reports.QUERY.finditer(data)
        need(data.count(b'Print Assumptions') == 1 and query.end() == len(data)
             and query[1].decode().split() == group, 'terminal assumption group')
    all_groups = {**previous, **extra}
    names = [q for row in all_groups.values() for q in row]
    files = {q.split('.')[1] for q in names}
    need(len(names) == len(set(names)) == 1605 and len(files) == 324
         and len(all_groups) == 15, 'incomplete or overlapping groups')
    return extra, dict(distinct_names=len(names), distinct_files=len(files),
                       groups={k: len(row) for k, row in all_groups.items()},
                       group_sha256=digest(encode(all_groups)))


def run(name=None):
    need(Path(reports.__file__) == PREVIOUS / 'reports.py' and
         sha(PREVIOUS / 'reports.py') == '8d76af5bfd4e0eae320c96fc7f22d8f44dda6c54cfe5739a0c4d843a30502018',
         'different base reviewer')
    prior = reports.run(name)
    _, groups = reports.roster()
    comparison = pinned((HERE / 'comparison.json').read_bytes(),
                        'e42acfb411f5e7eb1911640805885b6bb42fc9f3e5e8a81342dea585d66fb3f3')
    provisional(comparison)
    queries = pinned((HERE / 'queries.json').read_bytes(),
                     'f6e1fca81097e7ac5e68d3e88ed2b386213c80e2926c40f76ffe826fd55916e0')
    extra, summary = extend(groups, comparison['groups'], queries)
    if name is None:
        return dict(prior, **summary)
    pins = read(BASE / name / 'source-pins.json')
    need(set(extra) <= set(read(BASE / name / 'source-plan.json')['targets']), 'missing target')
    for key, group in extra.items():
        saved = reports.review(name, key, pins[key], [group])
        need(saved['closed'] == 1, 'open group')
        if key == COMBINED:
            paired = reports.checked_report(BASE / name, queries)
            need(paired['closed'] is True and paired['names'] == len(group)
                 and paired['receipt_sha256'] == saved['receipt_sha256']
                 and paired['command_log_sha256'] == saved['log_sha256']
                 and saved['timings'] == [paired['timing']], 'second log review')
        fields = ('source_sha256', 'receipt_sha256', 'log_sha256')
        prior['reports'][key] = dict({k: saved[k] for k in fields}, timing=saved['timings'][0])
    need(set(prior['reports']) == set(summary['groups']), 'missing report')
    return dict(prior, closed_commands=len(prior['reports']), **summary)


if __name__ == '__main__':
    need(sys.argv[1:] == ['--preview'] or (len(sys.argv) == 3 and sys.argv[1] == '--finish'),
         'expected --preview or --finish NAME')
    sys.stdout.buffer.write(encode(run(None if len(sys.argv) == 2 else sys.argv[2])))
