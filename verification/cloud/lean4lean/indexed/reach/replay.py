"""Verify the Reach archive or recompile all pinned sources using Rocq 9.2."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
EVIDENCE = ROOT.parent / 'evidence'
PARENT = '9b684828422663552144190d4752756957ce3fce4857e4c7555347911652dd68'
PIN = 'eccccc03e0e61d64df825fe9a7258a85fc948129249134bab3079e625e6c70a9'
TAGS = 'LeanPort Joint Grove Front Bridge FibreCheck Reach'.split()
FLAGS = [arg for tag in TAGS for arg in ('-Q', tag, tag)]
ORDER = ('Boundary Probe Positive Read Switch Separate Gap Unfold Pull Header '
         'Focus Collapse Spine Oracle Infer OracleStep Batch Retract Erasure Gate').split()
ORACLE = 'LeanPort/InferSoundness.v'


def require(ok, label):
    if not ok:
        raise ValueError(label)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compile_all(work, paths, jobs):
    """Keep compilation parallel without admitting dependencies to rocq check."""
    dep = subprocess.check_output(['rocq', 'dep', '-dyndep', 'no', *FLAGS, *paths],
                                  cwd=work, text=True)
    graph = {}
    for line in dep.splitlines():
        out, inputs = line.split(':', 1)
        dest = out.split()[0].removesuffix('o')
        graph[dest] = {item[:-1] for item in inputs.split() if item.endswith('.vo')}
    require(graph.keys() == paths.keys(), 'dependency graph')
    require(all(ds <= graph.keys() for ds in graph.values()), 'unknown dependency')

    def build(dest):
        log = work / (dest + '.log')
        with log.open('w') as output:
            run = subprocess.run(['rocq', 'compile', '-q', '-noglob', *FLAGS, dest],
                                 cwd=work, stdout=output, stderr=subprocess.STDOUT)
        if run.returncode:
            raise RuntimeError(f'{dest} failed, see {log}')

    todo = TopologicalSorter(graph)
    todo.prepare()
    active = {}
    with ThreadPoolExecutor(jobs) as pool:
        while todo.is_active():
            for dest in todo.get_ready():
                active[pool.submit(build, dest)] = dest
            done, _ = wait(active, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                todo.done(active.pop(task))
    targets = ['Reach.' + name for name in ORDER]
    with (work / 'kernel.log').open('w') as output:
        subprocess.run(['rocq', 'check', '-o', '-bytecode-compiler', 'yes', *FLAGS, *targets],
                       cwd=work, stdout=output, stderr=subprocess.STDOUT, check=True)


def archive(name, expected):
    path = EVIDENCE / f'lean4lean-{name}-v1.json.xz'
    require(digest(path) == expected, name + ' archive digest')
    return json.loads(lzma.decompress(path.read_bytes()))


def module(dest):
    return dest[:-2].replace('/', '.')


def query_names(dest, source):
    labels = re.findall(r'^Print Assumptions (\w+)\.$', source, re.M)
    if dest != ORACLE:
        proved = re.findall(r'^(?:Lemma|Theorem|Example|Fact|Corollary|Proposition) (\w+)',
                            source, re.M)
        require(sorted(labels) == sorted(proved), dest + ' missing proof query')
        require(not re.search(r'\b(?:Axiom|Admitted|admit_tac|Abort|Parameter)\b', source),
                dest + ' unchecked declaration')
    require(labels and len(labels) == len(set(labels)), dest + ' query inventory')
    return {module(dest) + '.' + q for q in labels}


def kernel(text, names, queries, count):
    libs = re.findall(r'^Checking library: (\S+)$', text, re.M)
    project = {lib for lib in libs if not lib.startswith(('Stdlib.', 'Corelib.'))}
    require(len(libs) == len(set(libs)) == count and project == names, 'dependency closure')
    require(text.count('Modules were successfully checked') == 1, 'kernel completion')
    require(text.count('CONTEXT SUMMARY') == 1, 'kernel summary')
    summary = text.split('CONTEXT SUMMARY')[-1]
    for key in ('Axioms', 'Constants/Inductives relying on type-in-type',
                'Constants/Inductives relying on unsafe (co)fixpoints',
                'Inductives whose positivity is assumed'):
        require('* ' + key + ': <none>' in summary, key)
    checked = re.findall(r'^  checking cst:((?:Reach\.|LeanPort\.InferSoundness\.)\S+)$',
                         text, re.M)
    require(queries <= set(checked) and len(checked) == len(set(checked)), 'kernel constants')


def check_run(text, n, names, queries):
    expected = names - {'FibreCheck.Rows', 'FibreCheck.Separation'}
    if n == 4:
        expected -= {'Grove.SelectorGate', 'Grove.SelectorLocal', 'Grove.SelectorReplay',
                     'Front.HeadScan', 'Front.HeadStep', 'Bridge.Chronology'}
    if n >= 16:
        expected.add('LeanPort.InferSoundness')
    expected.update('Reach.' + name for name in ORDER[:n])
    asked = set().union(*(qs for dest, qs in queries.items() if module(dest) in expected))
    kernel(text, expected, asked, len(expected) + 167)


def evidence(data, parent, lean_root):
    require(data['version'] == parent['version'] and data['parent'] == PARENT, 'parent')
    for k in ['full_port_complete', 'proof_acceptance']:
        require(data[k] is False, k)
    pins = json.loads((ROOT / 'dependent/pins.json').read_text())
    require(pins['lean_revision'] == data['lean_revision'], 'LeanPort revision')
    oracle = next(r for r in pins['files'] if r['namespace'] == 'LeanPort'
                  and r['path'] == 'rocq/InferSoundness.v')
    require(data['sources'][0][:3] == [ORACLE, oracle['path'], oracle['sha256']], 'oracle pin')
    names = {module(row[0]) for row in parent['sources']}
    require(len(names) == 226, 'parent inventory')
    expected = {ORACLE} | {f'Reach/{name}.v' for name in ORDER}
    require(set(data['queries']) == set(data['logs']) == expected, 'compiler inventory')
    require([s[0] for s in data['sources']] == [ORACLE] + [f'Reach/{n}.v' for n in ORDER],
            'source order')
    paths = {}
    queries = {k: set(v) for k, v in data['queries'].items()}
    for dest, source, sha, obj in parent['sources'] + data['sources']:
        base = lean_root if dest.startswith('LeanPort/') else ROOT
        if base is not None:
            path = paths[dest] = base / source
            require(digest(path) == sha, source)
            if dest in queries:
                require(query_names(dest, path.read_text()) == queries[dest], dest)
        if dest in queries:
            require(data['logs'][dest] == 'Closed under the global context\n' * len(queries[dest]),
                    dest + ' compiler output')
        require(data['rebuilt'][dest] == obj, dest + ' rebuilt object')
    require(len(data['rebuilt']) == 247, 'object inventory')
    require(sum(map(len, queries.values())) == 181 and len(queries[ORACLE]) == 8, 'query count')
    require([s[1] for s in data['stages']] == [4, 7, 10, 13, 16, 18, 19, 20], 'stages')
    for commit, n, text in data['stages']:
        require(re.fullmatch('[0-9a-f]{40}', commit), 'source commit')
        check_run(text, n, names, queries)
    for n in (19, 20):
        check_run(data['fresh'][str(n)], n, names, queries)
    require(data['fresh_logs'] == data['logs'], 'clean compilation transcripts')
    return paths, names, queries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-root', type=Path, help='root of pinned lean4lean-to-rocq-hol')
    parser.add_argument('--build', type=Path, help='fresh directory to create')
    parser.add_argument('--jobs', type=int, default=2)
    args = parser.parse_args()
    if args.jobs < 1 or (args.build and not args.lean_root):
        parser.error('use positive --jobs and supply --lean-root for --build')
    parent = archive('fibrecheck', PARENT)
    data = archive('reach', PIN)
    paths, names, queries = evidence(data, parent, args.lean_root)
    print('Verified ten archived transcripts, 173 Reach queries and eight LeanPort queries.')
    if not args.lean_root:
        print('LeanPort source comparison omitted. Use --lean-root to include it.')
    if not args.build:
        return
    work = args.build
    require(subprocess.check_output(['rocq', '--version'], text=True) == data['version'], 'version')
    work.mkdir()
    for tag in TAGS:
        (work / tag).mkdir()
    for dest, path in paths.items():
        shutil.copyfile(path, work / dest)
    compile_all(work, paths, args.jobs)
    for dest in paths:
        if dest in queries:
            require((work / (dest + '.log')).read_text() == data['logs'][dest], dest + ' replay')
    check_run((work / 'kernel.log').read_text(), len(ORDER), names, queries)
    same = sum(digest(work / (d + 'o')) == data['rebuilt'][d] for d in paths)
    print(f'Clean recursive check passed. {same}/{len(paths)} objects matched byte for byte.')


if __name__ == '__main__':
    main()
