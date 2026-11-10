#!/usr/bin/env python3
"""Rebuild and independently kernel-check the concrete checker compiler chain.

Run in the Rocq environment (the audit container supplies coqc/coqchk). All
compilation and kernel checking is serial. A failed build is retained for
inspection; no unchecked cached proof objects are accepted by this runner.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build-directory', type=Path, help='New empty build directory; retained on completion.')
    args = parser.parse_args()
    if args.build_directory:
        build = args.build_directory.resolve()
        build.mkdir(parents=True, exist_ok=True)
        if any(build.iterdir()):
            parser.error('build directory must be empty')
    else:
        build = Path(tempfile.mkdtemp(prefix='conagua-checker-'))
    print(f'Build directory: {build}', flush=True)
    runner = (SCRIPTS / 'verify_components.sh').read_text()
    generic = re.search(r'TASK_MODULES=\(([^\n]+)\)', runner).group(1).split()
    for name in generic:
        shutil.copy2(ROOT / 'rocq' / f'{name}.v', build / f'{name}.v')
    export = ROOT / 'con-agua-hol-light/artifact/staged'
    commands = [
        ['embed_artifact.py', str(build)],
        ['embed_checker.py', str(export), str(build)],
        ['compare_checker_code.py', str(build), '--count', '1819'],
        ['checker_obligations.py', str(build)],
        ['link_checker_artifact.py', str(build)],
        ['abi_checker.py', str(build)],
        ['inline_checker.py', str(export), str(build)],
    ]
    for script, *rest in commands:
        subprocess.run(['python3', str(SCRIPTS / script), *rest], check=True)
    embedding = json.loads((build / 'manifest.json').read_text())
    code = json.loads((build / 'code-comparisons.json').read_text())
    inline = json.loads((build / 'inline-comparisons.json').read_text())
    abi = json.loads((build / 'abi-comparisons.json').read_text())
    artifacts = [p.stem for p in sorted(build.glob('X64Artifact[0-9]*.v'))] + ['X64Artifact', 'X64ArtifactAbi']
    modules = (generic + artifacts + embedding['table_modules'] + embedding['source']['modules']
               + embedding['inlined']['modules'] + embedding['compiler_tree_modules']
               + ['AguaCheckerWF', 'AguaCheckerEntry', 'AguaCheckerTrampoline']
               + [batch['module'] for batch in code['batches']]
               + ['AguaCheckerCodeProgram', 'AguaCheckerArtifactLink', 'AguaCheckerArtifactCompiler']
               + abi['modules']
               + inline['modules'])
    if len(set(modules)) != len(modules):
        raise ValueError('duplicate module in build order')
    snapshot = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob('*.v'))}
    (build / 'source-sha256.json').write_text(json.dumps(snapshot, indent=2) + '\n')
    log_path = build / 'kernel.log'
    with log_path.open('w', buffering=1) as log:
        for index, module in enumerate(modules):
            print(f'[{index + 1}/{len(modules)}] {module}', flush=True)
            print(f'Checking {module}', file=log)
            start = time.monotonic()
            process = subprocess.run(['coqc', '-R', str(build), 'ConLeche', str(build / f'{module}.v')],
                                     stdout=log, stderr=subprocess.STDOUT)
            print(f'Exit {process.returncode}; {time.monotonic() - start:.1f}s', file=log)
            if process.returncode:
                raise SystemExit(f'{module} failed; inspect {log_path}')
        print('Independently checking all compiled proof objects.', flush=True)
        process = subprocess.run(['coqchk', '-silent', '-o', '-R', str(build), 'ConLeche',
                                  *('ConLeche.' + name for name in modules)],
                                 stdout=log, stderr=subprocess.STDOUT)
        process.check_returncode()
    print(f'PASS concrete compiler/artifact and exact inliner chain; kernel log: {log_path}')
    print('Driver allocation, staged checker/arena refinement and the final acceptance theorem remain separate obligations.')


if __name__ == '__main__':
    main()
