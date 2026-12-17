"""Read-only, independent comparison of the two provisional Rocq report selections.

Run at the repository root. --predict uses only frozen historical inputs.
The default also compares candidate delta.json, queries.json and rocq/*.v.
Optional --log checks one *copied* timed compiler log with a known SHA-256.
Use rocq_group_report.checked_report separately to authenticate its successful
receipt, source and .vo. Neither a log nor this program is a kernel audit.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

FLAGS = dict(proof_acceptance=False, full_port_complete=False)
BASE = 'b7301543931391d399595733ba3deec6b26d8dfb266de84b2f73c15ba4e202f4'
VIA = '5a54cf249d839a99958f0d35098d36e55241fb9f0fe7d6b2ca0140c0f09ddd10'
FAMILIES = {
    'x64': ('x64-rom-pair-report-v8', '2464f3e0d7afccd927b3fc5d87cc98a79e2d1388914ecb46d6d2d8c345fd26c3',
            'x64-rom-install-fold-v1', '46b24324a9fd4661bde461f3a80e32a6bea0e348da6e6a6264e478267d4da1b0',
            'x64-rom-front-audit-v1', 'X64FrontAuditAssumptions', 74, 448,
            'fbe294f88ffb4dbd340b625d4d012a142abf32aebd90bbeeaa893c299c5c0d59',
            ['x64-rom-' + s + '-v1' for s in ('list-call', 'reserved-calls', 'reserved-return',
             'front-pair', 'front-slots', 'front-decision', 'all-pins', 'install-fold')]),
    'worker': ('agua-worker-list-stores-v2', '4b0cc276acb780140fedb463f591a26e300d2c473dfae482ba341d405354bf75',
               'agua-worker-memo-start-v1', 'fd4d6e97eb190317b9c8d97b95d2eaa3cd0f0985f18337d916eadf54ae1a3571',
               'agua-worker-list-audit-v1', 'AguaLWorkerAuditAssumptions', 137, 393,
               'fe8e5c30084afd288328f950b4505872d37337940e9bb3c5fe530e3162eeb564',
               ['agua-worker-' + s + '-v1' for s in ('list-report', 'publications-report',
                'scratch-report', 'scratch-writes', 'memo-start')]),
}


def need(ok, why):
    if not ok:
        raise ValueError(why)


def digest(raw):
    return sha256(raw).hexdigest()


def encode(obj):
    return (json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def read(path, pin=None):
    need(path.is_file() and not path.is_symlink(), f'not a plain file: {path}')
    raw = path.read_bytes()
    need(pin is None or digest(raw) == pin, f'wrong input hash: {path}')
    return raw


def doc(raw):
    def unique(pairs):
        obj = dict(pairs)
        need(len(obj) == len(pairs), 'duplicate JSON key')
        return obj
    obj = json.loads(raw, object_pairs_hook=unique)
    need(all(obj[k] is False for k in FLAGS), 'incorrect acceptance flags')
    return obj


def plan(parent, changed, roots):
    available = parent['modules'] | changed
    need(roots and len(set(roots)) == len(roots), 'duplicate or missing root')
    used, active = {}, set()

    def visit(n):
        if n in used:
            return
        need(n not in active, f'cycle at {n}')
        active.add(n)
        row = available[n]
        need(len(row['imports']) == len(set(row['imports'])), f'duplicate import {n}')
        for dep in row['imports']:
            visit(dep)
        active.remove(n)
        used[n] = row
    for root in roots:
        visit(root)
    need(set(changed) <= set(used), 'unreachable change')
    current = dict(parent, order=list(used), targets=roots, modules=used, module_count=len(used))
    pins = {n: row['sha256'] for n, row in used.items()}
    delta = dict(schema='rocq_plan_delta_v1', base_sha256=digest(encode(parent)),
                 targets=roots, changed={n: row for n, row in used.items()
                                        if parent['modules'].get(n) != row},
                 plan_sha256=digest(encode(current)), pins_sha256=digest(encode(pins)), **FLAGS)
    return current, delta


def expand(parent, raw):
    d = doc(raw)
    current, expected = plan(parent, d['changed'], d['targets'])
    need(raw == encode(expected), 'delta, reachability, full plan or pins mismatch')
    return current


def source(q):
    leaves = []
    for owner, names in q.items():
        need(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', owner) and type(names) is list and names,
             'invalid query group')
        for name in names:
            need(name.split('.')[:3] == ['ConLeche', owner, owner] and name.count('.') == 3
                 and re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name.split('.')[-1]), 'wrong name: ' + name)
            leaves.append(name)
    need(leaves and len(set(leaves)) == len(leaves), 'duplicate or missing query')
    return ('(** One assumption traversal for the whole selection. The report\n'
            '    must print a closed context before any kernel review. *)\n'
            'From ConLeche Require Import ' + '\n  '.join(q) + '.\n\n'
            'Print Assumptions ' + '\n  '.join(leaves) + '.\n').encode()


def row(name, q):
    return dict(path=f'rocq/{name}.v', imports=sorted(q), sha256=digest(source(q)))


def verify_queries(d, name, q):
    need(d['report'] == name and d['report_sha256'] == digest(source(q)), 'wrong report')
    need(type(d['files']) is type(d['names']) is int and d['files'] == len(q)
         and d['names'] == sum(map(len, q.values())), 'wrong counts')
    need(list(d['queries'].items()) == list(q.items()), 'order, grouping or theorem disagreement')


def closed(raw, report):
    lines = raw.decode('utf-8').splitlines()
    head = report.index(b'Print Assumptions ')
    tail = len(report.rstrip())
    need(len(lines) >= 2 and lines[-2] == 'Closed under the global context'
         and lines.count(lines[-2]) == 1 and raw.count(b'[Print~Assumptions~') == 1
         and not any(s.lstrip().startswith(('Axioms:', 'Section Variables:', 'Error:')) for s in lines)
         and re.fullmatch(rf'Chars {head} - {tail} \[Print~Assumptions~ConLeche\..*\] [0-9]+(?:\.[0-9]*)? secs .*',
                          lines[-1]), 'closed-context output does not match the single command')
    return dict(log_sha256=digest(raw), final_timing=lines[-1], closed=True)


def imports_of(rows, report):
    pending, seen = rows[report]['imports'][:], set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(rows[name]['imports'])
    return seen


def review(evidence, shared, family, args):
    origin, h0, previous, h1, current, report, files, names, group_pin, refs = FAMILIES[family]
    compiled = expand(shared, read(evidence / origin / 'delta.json', h0))
    old = expand(shared, read(evidence / previous / 'delta.json', h1))
    rows, roots = old['modules'], old['targets']
    need(all(rows[n] == r for n, r in compiled['modules'].items())
         and roots[:len(compiled['targets'])] == compiled['targets'], 'compiler selection changed')
    raw = [read(evidence / ref / 'queries.json') for ref in refs]
    need(digest(b''.join(sha256(item).digest() for item in raw)) == group_pin, 'old queries changed')
    # Earlier worker publications retain this separate dependency and its own queries.
    preserved = ({'AguaLArenaStoreReflag': '8dea6af5c2b4a9ed205fb86b695b0df6e9fffc7c78a1c3fece64118d88798561'}
                 if family == 'worker' else {})
    merged, groups = {}, {}
    for item in raw:
        d = doc(item)
        name, q = d['report'], d['queries']
        verify_queries(d, name, q)
        need(row(name, q) == rows[name] and name not in groups, 'old report is not query-only')
        need(not (merged.keys() & q.keys()), 'overlapping groups')
        merged.update(q)
        groups[name] = [d['files'], d['names']]
        preserved.update(d.get('preserved', {}))
    need(all(rows[n]['sha256'] == pin for n, pin in preserved.items()), 'preserved source changed')
    need(len(merged) == files and sum(map(len, merged.values())) == names, 'wrong coverage')
    need(list(groups) == [n for n in roots if n.endswith('Assumptions') and n not in compiled['modules']],
         'wrong replacement set or order')
    need(set(rows) - compiled['modules'].keys() == merged.keys() | groups.keys() | preserved.keys(),
         'unaccounted extension')
    need(not any(set(r['imports']) & groups.keys() for r in rows.values()), 'removed report is imported')
    need(report not in rows and report not in shared['modules'], 'report collision')
    retained = {n: r for n, r in rows.items() if n not in groups}
    retained[report] = row(report, merged)
    expected, change = plan(shared, retained, [n for n in roots if n not in groups] + [report])
    report_bytes = source(merged)
    # Static import closures measure shared dependencies, not seconds or proof cost.
    before = [imports_of(rows, n) for n in groups]
    after = imports_of(retained, report)
    need(set.union(*before) == after, 'different combined import closure')
    result = dict(report=report, groups=groups, files=files, names=names, targets=expected['targets'],
                  original_sources=len(rows), compiler_sources=len(compiled['modules']),
                  sources=len(retained), imports=sum(len(r['imports']) for r in retained.values()),
                  preserved=sorted(preserved), report_bytes=len(report_bytes),
                  earlier_import_closures=list(map(len, before)), merged_import_closure=len(after),
                  print_range=[report_bytes.index(b'Print Assumptions '), len(report_bytes.rstrip())],
                  report_sha256=digest(report_bytes), plan_sha256=change['plan_sha256'],
                  pins_sha256=change['pins_sha256'], delta_sha256=digest(encode(change)),
                  candidate_checked=False, closed_context=None, receipt_checked=False, **FLAGS)
    if not args.predict:
        path = args.candidate or evidence / current
        candidate = doc(read(path / 'queries.json'))
        verify_queries(candidate, report, merged)
        need(set(candidate) == {'report', 'report_sha256', 'files', 'names', 'queries', *FLAGS},
             'unexpected candidate fields')
        need(read((args.reports or args.root / 'rocq') / (report + '.v')) == report_bytes,
             'wrong emitted report source')
        need(read(path / 'delta.json') == encode(change), 'different plan, paths, pins, imports or roots')
        result['candidate_checked'] = True
        if args.log:
            result['closed_context'] = closed(read(Path(args.log[0]), args.log[1]), report_bytes)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument('--root', type=Path, default=Path.cwd())
    p.add_argument('--family', choices=FAMILIES)
    p.add_argument('--predict', action='store_true')
    p.add_argument('--candidate', type=Path, help='alternate directory for candidate query and delta')
    p.add_argument('--reports', type=Path, help='alternate directory for merged .v files')
    p.add_argument('--log', nargs=2, metavar=('COPIED_LOG', 'SHA256'))
    args = p.parse_args()
    need(not (args.log or args.candidate) or (args.family and not args.predict),
         'choose a single family and omit --predict for a custom candidate or log')
    evidence = args.root / 'verification/cloud/evidence'
    base = doc(read(evidence / 'agua-elf-request-rows-v1/plan.json', BASE))
    shared = expand(base, read(evidence / 'agua-output-report-v1/delta.json', VIA))
    selected = [args.family] if args.family else FAMILIES
    print(json.dumps({k: review(evidence, shared, k, args) for k in selected}, indent=2))


if __name__ == '__main__':
    main()
