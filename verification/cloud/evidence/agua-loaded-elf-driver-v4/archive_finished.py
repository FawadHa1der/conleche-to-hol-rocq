"""Preserve finished module records and outputs from a running compile-only build."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile

import rocq_incremental as runner
from linux_job import sha, exclusive_json


def save(build, start, end, dest):
    identity = json.loads((build / 'identity.json').read_bytes())
    runner.need(identity['compile_only'] is True, 'only diagnostic compiles may use this helper')
    order = json.loads((build / 'coqdep.json').read_bytes())['order']
    runner.need(1 <= start <= end <= len(order), 'invalid inclusive subset')
    prefix = Path(identity['runtime']['OCAMLPATH']).parent
    runtime = runner.runtime_paths(prefix)
    tools = {name: sha(prefix / 'bin' / name) for name in ('coqc', 'coqchk', 'coqdep', 'ocamlc')}
    origins = runner.Origins([build], tools, runner.fresh.libraries(prefix), runtime)
    _, plan = origins.context(build)
    runner.fresh.validate_order(order, plan['modules'], plan['order'])
    files = set()
    if start == 1:
        files.update(build / name for name in ('identity.json', 'source-pins.json', 'source-plan.json',
                                                'coqdep.json', 'dependency-adjacency.json'))
        files.update((build / 'controls').iterdir())
        files.update(build / (name + '.v') for name in order)
        # Both dependency jobs and all three version/library probes have finished
        # before a successful compilation marker exists. Never take live output.
        probes = []
        for receipt in (build / 'evidence').glob('*/receipt.json'):
            record = json.loads(receipt.read_bytes())
            if record['command'][1] in ('-sort', '-R', '--version', '-version', '-where'):
                runner.need(record['exit_code'] == 0, 'unsuccessful probe')
                probes.append(receipt)
        runner.need(len(probes) == 5, 'missing probes')
        for receipt in probes:
            files.update(receipt.parent.iterdir())

    compiled = 0
    for name in order[start-1:end]:
        record = origins.module(build, name)
        runner.need(record is not None, 'no successful marker for ' + name)
        files.update([build / 'compiled' / (name + '.json'), build / (name + '.vo')])
        receipt = Path(record['original_compile_receipt']['receipt'])
        if receipt.parents[2] == build:
            compiled += 1
            files.update(receipt.parent.iterdir())
            for path in (build / ('.' + name + '.aux'), build / (name + '.glob')):
                if path.is_file():
                    files.add(path)
    origins.recheck()
    name = f'compiled-{start:04d}-{end:04d}'
    archive = dest / (name + '.tar.gz')
    paths = {str(p.relative_to(build.parent)): sha(p) for p in sorted(files)}
    with tarfile.open(archive, 'x:gz', compresslevel=3) as out:
        for p in sorted(files):
            runner.need(p.is_file() and p.resolve() == p and p.is_relative_to(build), str(p))
            out.add(p, arcname=str(p.relative_to(build.parent)), recursive=False)
    with tarfile.open(archive, 'r:gz') as src:
        for item in src:
            runner.need(item.isfile() and hashlib.file_digest(src.extractfile(item), 'sha256').hexdigest()
                        == paths.pop(item.name), 'archive entry mismatch')
    runner.need(not paths, 'incomplete archive')
    origins.recheck()
    summary = dict(build=str(build), start=start, end=end, last=order[end-1], new_compiles=compiled,
                   reused=end-start+1-compiled, files=len(files), file=archive.name, sha256=sha(archive),
                   plan_sha256=identity['plan_sha256'], recursive_kernel_checked=False,
                   proof_acceptance=False, full_port_complete=False)
    exclusive_json(dest / (name + '.json'), summary)
    print(json.dumps(summary, sort_keys=True))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('start', type=int)
    parser.add_argument('end', type=int)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    save(args.build.resolve(strict=True), args.start, args.end, args.destination.resolve(strict=True))
