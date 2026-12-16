"""Compare bounded failures to repaired compiles using just the published archives."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import rocq_diagnostic_archive as retry

MODULES = ('AguaLPendingHighShort', 'X64NanonPushReads')


def commands(original, folder, succeeded):
    meta = retry.parse((folder / 'verify.json').read_bytes())
    name, tree = retry.decode(original, retry.V4,
        retry.read_path(folder / 'build.retry.xz', meta['archive_sha256']))
    retry.need(name == folder.name, 'unexpected build')
    summary = retry.validate(name, tree)
    retry.need(all(meta[k] == v for k, v in summary.items()), 'retry summary mismatch')
    result = retry.parse(tree['result.json'].data)
    found = {}
    for mod in MODULES:
        if succeeded:
            retry.need(mod in result['compiled_modules'], 'not a fresh success')
            ref = retry.parse(tree['compiled/' + mod + '.json'].data)
        else:
            ref = result['failed_modules'][mod]
        path = Path(ref['receipt'])
        raw = tree['evidence/' + path.parent.name + '/receipt.json'].data
        retry.need(retry.digest(raw) == ref['receipt_sha256'], 'receipt mismatch')
        r = retry.parse(raw)
        retry.need(r['command'][-1] == mod + '.v' and Path(r['cwd']).name == name,
                   'unexpected command')
        retry.need(not r['proof_acceptance'] and not r['full_port_complete'], 'status')
        if succeeded:
            retry.need(r['status'] == 'command_passed_not_proof_accepted' and
                       r['exit_code'] == 0, 'compiler failure')
        else:
            retry.need(r['status'] == 'resource_stopped' and r['failure'] ==
                       'RuntimeError: wall time cap', 'expected a timeout')
        found[mod] = r
    return found


def inputs(r, mod):
    root = Path(r['cwd'])
    source = str(root / (mod + '.v'))
    rest = {str(Path(k).relative_to(root)) if Path(k).is_relative_to(root) else k: v
            for k, v in r['inputs'].items() if k != source}
    retry.need(len(rest) == len(r['inputs']) - 1, 'input collision')
    return r['inputs'][source], rest


def main():
    base = HERE.parent / 'agua-pending-erec-suffix-v4/build.tar.gz'
    _, original = retry.read_base(retry.read_path(base, retry.V4))
    old = commands(original, HERE.parent / 'agua-ordered-effects-v2', False)
    new = commands(original, HERE, True)
    report = {}
    for mod in MODULES:
        left, right = old[mod], new[mod]
        for key in ('policy', 'command', 'runner_sha256', 'executable'):
            retry.need(left[key] == right[key], 'changed ' + key)
        a, deps = inputs(left, mod)
        b, after = inputs(right, mod)
        # The extended plan has new roots and a new origin and staging paths.
        changed = {key for key in deps if deps[key] != after.get(key)}
        retry.need(a != b and deps.keys() == after.keys() and
                   changed == {'source-plan.json', 'source-pins.json', 'identity.json'},
                   'dependency or compiler control changed')
        report[mod] = dict(timeout_seconds=left['policy']['timeout_seconds'],
                           stopped_elapsed_seconds=left['elapsed_seconds'],
                           compiled_elapsed_seconds=right['elapsed_seconds'],
                           unchanged_objects=sum(k.endswith('.vo') for k in deps),
                           unchanged_controls=sum(k.startswith('controls/') for k in deps),
                           changed_build_metadata=sorted(changed), old_source=a, new_source=b)
    print(json.dumps(dict(commands=report, proof_acceptance=False,
                          full_port_complete=False), indent=2))


if __name__ == '__main__':
    main()
