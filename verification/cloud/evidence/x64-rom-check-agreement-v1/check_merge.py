"""Reconstruct the mapped and fuel report union without the selection driver."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
from types import SimpleNamespace

here = Path(__file__).resolve().parent
e = here.parent
rocq = e.parents[2] / 'rocq'
lib = e / 'rocq-merge-reports-v1/check_merge.py'
if sha256(lib.read_bytes()).hexdigest() != '78f6a7d26db57efe5f0338d3d69a6cd5701ff5c6c500ee30397e765a339ae8a9':
    raise ValueError('different independent checker')
c = SimpleNamespace(**runpy.run_path(str(lib)))
name = 'X64CheckAAgreementAssumptions'
drafts = (e / 'x64-rom-check-mapped-v1', e / 'x64-rom-check-fuel-v1')


def review(log=None):
    base = c.doc(c.read(e / 'agua-elf-request-rows-v1/plan.json', c.BASE))
    shared = c.expand(base, c.read(e / 'agua-output-report-v1/delta.json', c.VIA))
    donor = c.expand(shared, c.read(e / 'x64-rom-check-return-v6/delta.json',
        'a8b0cb35c1af51826e528666f28d40b25673803a99ef5777a5a54ded88e0d299'))
    prior = c.expand(shared, c.read(drafts[-1] / 'delta.json',
        '1083c05caf0f595db4fdc3197a606002677504a0610cbd587f78540434066041'))
    raw = [c.read(d / 'queries.json') for d in drafts]
    c.need(c.digest(b''.join(sha256(b).digest() for b in raw)) ==
           'b4be5975ab5c6d090d1b2ba0723b73fe0e8afbec8135fb7069c815e3e3f7ae8e', 'query pins')
    abi = json.loads(c.read(drafts[-1] / 'dependency-expansion.json',
        'cd460df95feac2c0c48c9d4c7e2f5012e51bd243e99c0b7324b7035c6e280098'))
    modules, roots = prior['modules'], prior['targets']
    reports, joined = [], {}
    for b in raw:
        old = c.doc(b)
        n, q = old['report'], old['queries']
        c.verify_queries(old, n, q)
        c.need(modules[n] == c.row(n, q) and c.read(rocq / (n+'.v')) == c.source(q)
               and q.keys().isdisjoint(joined), 'changed draft or duplicate')
        joined.update(q)
        reports.append(n)
    c.need(len(joined) == 8 and sum(map(len, joined.values())) == 32 and len(abi) == 5
           and all(modules[n] == r for n, r in (donor['modules'] | abi).items())
           and modules.keys() - donor['modules'].keys() == joined.keys() | abi.keys() | set(reports)
           and roots == donor['targets'] + ['X64DriverCheckAMapped', reports[0],
                                            'X64DriverCheckAComparison', reports[1]],
           'wrong extension')
    keep = {n: r for n, r in modules.items() if n not in reports}
    c.need(name not in modules and all(set(r['imports']).isdisjoint(reports) for r in keep.values()),
           'old query root still needed')
    keep[name] = c.row(name, joined)
    expected, delta = c.plan(shared, keep, [n for n in roots if n not in reports] + [name])
    closures = [c.imports_of(modules, n) for n in reports]
    union = c.imports_of(keep, name)
    c.need(union == set.union(*closures), 'wrong dependencies')
    c.verify_queries(c.doc(c.read(here / 'queries.json')), name, joined)
    src = c.source(joined)
    c.need(c.read(rocq / (name+'.v')) == src and c.read(here / 'delta.json') == c.encode(delta)
           and len(keep) == expected['module_count'] == 1801, 'changed report or plan')
    return dict(original=list(map(len, closures)), combined=len(union), names=32, files=8,
                plan_sha256=delta['plan_sha256'], pins_sha256=delta['pins_sha256'],
                report_sha256=c.digest(src), closed_context=c.closed(c.read(Path(log[0]), log[1]), src)
                if log else None, receipt_checked=False, **c.FLAGS)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--log', nargs=2, metavar=('COPIED_LOG', 'SHA256'))
    print(json.dumps(review(parser.parse_args().log), indent=2))
