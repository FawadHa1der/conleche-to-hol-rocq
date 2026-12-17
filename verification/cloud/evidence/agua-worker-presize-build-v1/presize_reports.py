"""Check the five new commands and all inherited assumption reports."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'agua-worker-pins-build-v1'
sys.path.insert(0, str(OLD))
import pin_reports as previous
from pin_reports import BASE, digest, encode, need, pinned, provisional, read, reports, sha

DIRECT = ['AguaLPendingRule' + key for key in ('Pointers', 'Nested', 'Sum', 'Stored')]
REPORT = 'X64AlignedPresizeAssumptions'
CATALOGUE = '707302520e684738f84f7951b35cdcfbeb370ac50c506e542336a46a9637a186'
QUERIES = 'deb55b8446e28f083132c435f21fc16b1add0c70282dc0ae60d3d82ecd3c9abf'
COVERAGE = 'edba12a7e264cfde4a295067f4a2e541a20a9764cb74f4325ea5d4e10e224a3c'


def additions(catalogue, manifest):
    provisional(catalogue, manifest)
    groups = catalogue['groups']
    need(list(groups)[:4] == DIRECT and len(groups) == 14 and catalogue['new_queries'] == 110,
         'group inventory')
    project = HERE.parents[3] / 'rocq'
    extra = {key:groups[key] for key in DIRECT}
    pairs = {key:qs for key,qs in groups.items() if key not in DIRECT}
    source = reports.report(pairs)
    need(list(pairs) == list(manifest['queries']) and pairs == manifest['queries'] and
         manifest['report'] == REPORT and manifest['files'] == 10 and manifest['names'] == 73 and
         source == (project / (REPORT+'.v')).read_bytes() and
         digest(source) == manifest['report_sha256'], 'report identity')
    extra[REPORT] = [q for group in pairs.values() for q in group]
    for key, names in extra.items():
        data = (project / (key+'.v')).read_bytes()
        matched, = reports.QUERY.finditer(data)
        need(matched[1].decode().split() == names and data.count(b'Print Assumptions') == 1
             and matched.end() == len(data), 'changed terminal queries')
    flat = [q for group in extra.values() for q in group]
    need(len(flat) == len(set(flat)) == 110 and len(extra[REPORT]) == 73
         and all(q.startswith('ConLeche.'+key+'.'+key+'.') for key,qs in groups.items() for q in qs),
         'unexpected name or count')
    return extra


def retained(past, now):
    need(past['closed_commands'] == now['closed_commands'] == 15 and
         past['distinct_files'] == now['distinct_files'] == 324 and
         past['distinct_names'] == now['distinct_names'] == 1605 and
         past['reports'] == now['reports'] and past['groups'] == now['groups'] and
         past['group_sha256'] == now['group_sha256'], 'prior reports changed')


def verify(build=None):
    need(sha(OLD / 'pin_reports.py') ==
         '613b283c0bc39d8741314b8bf57eb10370df82ae252af99c669fca25f578a658', 'old reviewer')
    catalogue = pinned((HERE/'comparison.json').read_bytes(), CATALOGUE)
    manifest = pinned((HERE/'queries.json').read_bytes(), QUERIES)
    extra = additions(catalogue, manifest)
    prior = pinned((HERE.parent/'agua-worker-pins-build-v3/coverage.json').read_bytes(), COVERAGE)
    provisional(prior)
    now = previous.run(build)
    need(now['group_sha256'] == prior['group_sha256'] and
         not set(extra).intersection(now['groups']), 'prior command inventory')
    groups = reports.roster()[1]
    old, _ = previous.extend(groups, read(OLD/'comparison.json')['groups'], read(OLD/'queries.json'))
    groups.update(old)
    need(digest(encode(groups)) == prior['group_sha256'], 'different prior roster')
    if build is not None:
        retained(prior, now)
    groups.update(extra)
    names = [name for group in groups.values() for name in group]
    files = {q.split('.')[1] for q in names}
    need(len(names) == len(set(names)) == 1715 and len(files) == 338, 'overlapping groups')
    now.update(distinct_names=len(names), distinct_files=len(files), group_sha256=digest(encode(groups)),
               groups={key:len(qs) for key,qs in groups.items()})
    if build is None:
        return now
    root = BASE / build
    source_pins = read(root/'source-pins.json')
    need(set(extra) <= set(read(root/'source-plan.json')['targets']), 'missing report target')
    for key, names in extra.items():
        saved = reports.review(build, key, source_pins[key], [names])
        need(saved['closed'] == 1, 'open assumption query')
        if key == REPORT:
            record = reports.checked_report(root, manifest)
            need(record['closed'] is True and record['names'] == len(names)
                 and record['receipt_sha256'] == saved['receipt_sha256']
                 and record['command_log_sha256'] == saved['log_sha256']
                 and saved['timings'] == [record['timing']], 'independent report mismatch')
        fields = ('source_sha256','receipt_sha256','log_sha256')
        now['reports'][key] = dict({k:saved[k] for k in fields},timing=saved['timings'][0])
    need(len(now['reports']) == 20 and set(now['reports']) == set(now['groups']), 'missing reports')
    now['closed_commands'] = 20
    return now


if __name__ == '__main__':
    need(sys.argv[1:] == ['--preview'] or (len(sys.argv) == 3 and sys.argv[1] == '--finish'),
         'expected --preview or --finish NAME')
    sys.stdout.buffer.write(encode(verify(None if len(sys.argv) == 2 else sys.argv[2])))
