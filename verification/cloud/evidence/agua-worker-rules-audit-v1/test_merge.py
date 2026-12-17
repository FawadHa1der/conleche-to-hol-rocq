"""Read-only controls. Mutations and example log strings never leave memory."""
from pathlib import Path
import json
import runpy
from types import SimpleNamespace

m = SimpleNamespace(**runpy.run_path(str(Path(__file__).with_name('check_merge.py'))))
root = Path.cwd()
evidence = root / 'verification/cloud/evidence'
base = m.doc(m.read(evidence / 'agua-elf-request-rows-v1/plan.json', m.BASE))
shared = m.expand(base, m.read(evidence / 'agua-output-report-v1/delta.json', m.VIA))
args = SimpleNamespace(root=root, candidate=None, reports=None, log=None, predict=False)


def reject(fn, *values):
    try:
        fn(*values)
    except ValueError:
        return
    raise AssertionError('accepted invalid input: ' + fn.__name__)


def test(family):
    path, report = m.FAMILIES[family][4:6]
    selection = evidence / path
    manifest, delta = selection / 'queries.json', selection / 'delta.json'
    file = root / 'rocq' / (report + '.v')
    expected = m.review(evidence, shared, family, args)
    if not expected['candidate_checked'] or expected['closed_context'] is not None:
        raise AssertionError('wrong comparison result')

    def mutate(target, raw):
        g = m.review.__globals__
        try:
            g['read'] = lambda p, pin=None: raw if p == target else m.read(p, pin)
            reject(m.review, evidence, shared, family, args)
        finally:
            g['read'] = m.read

    q = m.doc(m.read(manifest))
    q['queries'] = dict(reversed(list(q['queries'].items())))
    mutate(manifest, json.dumps(q).encode())
    first = next(iter(q['queries'].values()))
    first[0] = first[0].replace('ConLeche.', 'Wrong.')
    reject(m.source, q['queries'])
    mutate(file, m.read(file) + b'Print Assumptions Other.extra.\n')
    mutate(manifest, m.read(manifest).replace(b'{', b'{"names": 123,', 1))
    original = m.doc(m.read(delta))
    mutate(delta, m.encode(dict(original, targets=original['targets'][1:])))
    first = next(row for n, row in original['changed'].items() if n != report)
    first['sha256'] = 'f' * 64
    mutate(delta, m.encode(original))

    expansion = evidence / 'agua-worker-param-names-v1/dependency-expansion.json'
    extra = json.loads(m.read(expansion))
    extra[next(iter(extra))]['imports'] = []
    mutate(expansion, m.encode(extra))
    extra.pop(next(iter(extra)))
    mutate(expansion, m.encode(extra))
    q = m.doc(m.read(manifest))
    group = next(iter(q['queries'].values()))
    group[0] = group[-1] + '_changed'
    mutate(manifest, m.encode(q))

    start, stop = expected['print_range']
    source = m.read(file)
    good = ('Closed under the global context\n'
            f'Chars {start} - {stop} [Print~Assumptions~ConLeche....] 1.4 secs (1.u,0.4s)\n').encode()
    m.closed(good, source)
    for bad in (b'', b'Axioms:\n' + good, good * 2, good + b'extra\n',
                good.replace(b'Print', b'Check'), good.replace(b'Closed', b'Open'),
                good.replace(str(start).encode(), b'98765')):
        reject(m.closed, bad, source)
    print(family, 'source controls and synthetic log controls passed')


for key in m.FAMILIES:
    test(key)
