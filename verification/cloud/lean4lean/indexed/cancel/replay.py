"""Replay Cancel evidence or build just the new proofs against verified Reach objects."""
import argparse
import json
import lzma
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from reach import replay as reach
from reach.replay import digest, module, require

ARCHIVE = reach.EVIDENCE / 'lean4lean-cancel-v6.json.xz'
PIN = 'a36976154652efdbc0b016bcfde9fba3db6ab87f4138a4eebac43754434a4ac1'
ORDER = ('Strength Rank Machine Site World Pi Env Interpret Extra Constants '
         'Sound Cancel Lift Subject Recover Typed Steps Compute Trees Heads '
         'TreeRules Visible Residual Boundary Example Pointwise Canonical Frontier Fresh '
         'Motive ProbeCut Field OneSide Carrier Projector Repair Public').split()


def inventory(parent):
    sources, queries = {}, {}
    for name in ORDER:
        dest = f'Cancel/{name}.v'
        path = HERE / (name + '.v')
        sources[dest] = digest(path)
        # Local lemmas still produce kernel constants and need their own query.
        source = re.sub(r'^Local ', '', path.read_text(), flags=re.M)
        # Count explicitly requested induction schemes like the other results.
        # The recursive check requires the corresponding kernel constants.
        source = re.sub(r'^(?:Combined Scheme |Scheme |  with )(\w+)(?= (?::=|from ))',
                        r'Lemma \1', source, flags=re.M)
        queries[dest] = sorted(reach.query_names(dest, source))
    require(len(sources) == len(ORDER), 'duplicate module')
    return dict(parent=reach.PIN, version=parent['version'], lean_revision=parent['lean_revision'],
                proof_acceptance=False, full_port_complete=False, sources=sources, queries=queries)


def check(data, parent):
    expected = inventory(parent)
    for key, value in expected.items():
        require(data[key] == value, key)
    for key in ('proof_acceptance', 'full_port_complete'):
        require(data[key] is False, key)
    require(data.keys() == expected.keys() | {'logs', 'objects', 'kernel'}, 'archive fields')
    require(data['objects'].keys() == expected['sources'].keys(), 'object inventory')
    for dest, sha in data['objects'].items():
        require(re.fullmatch('[0-9a-f]{64}', sha), dest + ' object digest')
    logs = {d: 'Closed under the global context\n' * len(qs)
            for d, qs in expected['queries'].items()}
    require(data['logs'] == logs, 'compiler output')

    # Check every parent module, including the two not imported by Reach.
    text = data['kernel']
    names = {module(d) for d in parent['rebuilt'].keys() | expected['sources'].keys()}
    count = len(names) + 167  # Pinned Rocq Stdlib and Corelib closure.
    reach.kernel(text, names, set().union(*parent['queries'].values()), count)
    checked = re.findall(r'^  checking cst:(Cancel\.\S+)$', text, re.M)
    asked = set().union(*expected['queries'].values())
    require(asked <= set(checked) and len(checked) == len(set(checked)), 'Cancel constants')
    print(f'Checked {len(asked)} Cancel queries and recursive transcript for {count} libraries.')


def parent_objects(parent, base):
    for dest, sha in parent['rebuilt'].items():
        require(digest(base / (dest + 'o')) == sha, dest + ' parent object')
    print(f'Verified {len(parent["rebuilt"])} parent objects.')


def build(work, base, parent):
    require(subprocess.check_output(['rocq', '--version'], text=True) == parent['version'],
            'Rocq version')
    work.mkdir()
    (work / 'Cancel').mkdir()
    flags = [arg for tag in reach.TAGS for arg in ('-Q', str(base.resolve() / tag), tag)]
    flags += ['-Q', 'Cancel', 'Cancel']

    def run(command, log):
        with log.open('w') as output:
            proc = subprocess.run(['rocq', *command], cwd=work, stdout=output,
                                  stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(f'rocq {command[0]} failed, see {log}')
        return log.read_text()

    data = inventory(parent)
    data.update(logs={}, objects={})
    for dest, sha in data['sources'].items():
        shutil.copyfile(HERE / Path(dest).name, work / dest)
        require(digest(work / dest) == sha, dest + ' staged source')
        data['logs'][dest] = run(['compile', '-q', '-noglob', *flags, dest], work / (dest + '.log'))
        data['objects'][dest] = digest(work / (dest + 'o'))
    targets = ['Reach.' + name for name in reach.ORDER] + ['FibreCheck.Rows']
    targets.extend(module(dest) for dest in data['sources'])
    data['kernel'] = run(['check', '-o', '-bytecode-compiler', 'yes', *flags, *targets],
                         work / 'kernel.log')
    check(data, parent)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-root', type=Path, help='root of pinned lean4lean-to-rocq-hol')
    parser.add_argument('--parent-build', type=Path, help='verified Reach build to reuse')
    parser.add_argument('--build', type=Path, help='fresh Cancel build directory to create')
    parser.add_argument('--record', action='store_true', help='archive a newly checked build')
    args = parser.parse_args()
    if args.build and not (args.lean_root and args.parent_build):
        parser.error('--build needs --lean-root and --parent-build')
    if args.record and not args.build:
        parser.error('--record needs --build')
    parent = reach.archive('reach', reach.PIN)
    reach.evidence(parent, reach.archive('fibrecheck', reach.PARENT), args.lean_root)
    if not args.lean_root:
        print('LeanPort source comparison omitted. Use --lean-root to include it.')
    if args.parent_build:
        parent_objects(parent, args.parent_build)
    if not args.record:
        require(digest(ARCHIVE) == PIN, 'Cancel archive digest')
        archived = json.loads(lzma.decompress(ARCHIVE.read_bytes()))
        check(archived, parent)
    if not args.build:
        return
    data = build(args.build, args.parent_build, parent)
    if args.record:
        ARCHIVE.write_bytes(lzma.compress(json.dumps(data, sort_keys=True).encode()))
        print('Set PIN in replay.py to', digest(ARCHIVE))
    else:
        require(data['objects'] == archived['objects'], 'rebuilt Cancel objects')
        print('All Cancel objects match the archive byte for byte.')


if __name__ == '__main__':
    main()
