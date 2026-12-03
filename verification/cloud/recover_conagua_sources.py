#!/usr/bin/env python3
"""Recover accepted5684's generated source bytes; never run a proof tool.

Every generated source must match the historical source hash before publication.
The historical checkpoint supplies identity, not fresh Linux proof acceptance.
Existing outputs are preserved; failures and raw generator logs are retained.
"""
import argparse
import ast
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
CHECKPOINT = SCRIPTS / 'checker-typed-name-string-projection-checkpoint.json'
CHECKPOINT_SHA = '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def generators(checkpoint):
    selected = []
    for relative in checkpoint['files']:
        path = Path(relative)
        if (path.parent == Path('verification/x64') and path.name.endswith('_checker.py')
                and not path.name.startswith(('verify', 'compile', 'review'))):
            selected.append(path.name)
    # Preserve the established base generator order: the linker reads code metadata.
    base = ['embed_artifact.py', 'embed_checker.py', 'compare_checker_code.py',
            'checker_obligations.py', 'link_checker_artifact.py', 'abi_checker.py',
            'inline_checker.py']
    # This source generator predates the *_checker.py naming convention.
    selected.append('complete_driver_execution.py')
    return base, sorted(set(selected) - set(base))


def pinned_inputs(checkpoint, names):
    pending = [SCRIPTS / name for name in names]
    result = {}
    while pending:
        path = pending.pop()
        relative = str(path.relative_to(ROOT))
        if relative in result:
            continue
        expected = checkpoint['files'].get(relative)
        if expected is None or digest(path) != expected:
            raise ValueError(f'generator/support identity mismatch: {relative}')
        result[relative] = expected
        for node in ast.walk(ast.parse(path.read_text())):
            imported = []
            if isinstance(node, ast.Import):
                imported = [item.name for item in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                imported = [node.module]
            if set(imported) & {'os', 'subprocess', 'pty'}:
                raise ValueError(f'generator requires process-launch review: {relative}')
            for name in imported:
                local = SCRIPTS / (name + '.py')
                if local.is_file():
                    pending.append(local)
    for relative, expected in checkpoint['files'].items():
        if relative.startswith('con-agua-hol-light/artifact/'):
            if digest(ROOT / relative) != expected:
                raise ValueError(f'artifact identity mismatch: {relative}')
            result[relative] = expected
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT.parent / '.proof-native/linux-generated')
    parser.add_argument('--receipt', type=Path, required=True,
                        help='New immutable receipt path; existing paths are refused.')
    args = parser.parse_args()
    if args.receipt.exists() or args.receipt.is_symlink():
        parser.error('receipt already exists')
    if args.output.is_symlink():
        parser.error('output cannot be a symlink')
    if digest(CHECKPOINT) != CHECKPOINT_SHA:
        raise ValueError('historical checkpoint changed')
    checkpoint = json.loads(CHECKPOINT.read_text())
    pairs = {**checkpoint['dependencies'], **checkpoint['targets']}
    wanted = {name for name in pairs if not (ROOT / 'rocq' / (name + '.v')).exists()}
    if len(wanted) != 1128:
        raise ValueError('source layout changed; review the recovery scope')
    base, rest = generators(checkpoint)
    inputs = pinned_inputs(checkpoint, base + rest)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix='conagua-all-sources-', dir=output.parent))
    (stage / 'base').mkdir()
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    receipt = {
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'source reconstruction only; no compiler/kernel/proof acceptance',
        'full_port_complete': False, 'checkpoint_sha256': CHECKPOINT_SHA,
        'helper_sha256': digest(Path(__file__)), 'input_sha256': inputs,
        'expected_generated_count': len(wanted), 'output_directory': str(output),
        'staging_directory': str(stage), 'commands': [], 'generator_failures': [],
        'mismatched_generated_outputs': [], 'matched_generated': {}, 'success': False,
    }
    try:
        for index, name in enumerate(base + rest, 1):
            work = stage / ('base' if name in base else Path(name).stem)
            work.mkdir(exist_ok=True)
            command = [sys.executable, str(SCRIPTS / name)]
            if name in {'embed_checker.py', 'inline_checker.py'}:
                command.append(str(ROOT / 'con-agua-hol-light/artifact/staged'))
            command.append(str(work))
            if name == 'compare_checker_code.py':
                command.extend(['--count', '1819'])
            start = time.monotonic()
            result = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
            logs = {}
            for stream in ('stdout', 'stderr'):
                path = stage / (name + '.' + stream)
                path.write_text(getattr(result, stream))
                logs[stream] = {'path': str(path), 'sha256': digest(path)}
            row = {'generator': 'verification/x64/' + name, 'argv': command,
                   'exit_code': result.returncode, 'seconds': time.monotonic() - start,
                   'logs': logs, 'outputs': {}}
            receipt['commands'].append(row)
            if result.returncode:
                receipt['generator_failures'].append(name)
                continue
            for path in sorted(work.glob('*.v')):
                actual = digest(path)
                row['outputs'][path.name] = actual
                if path.stem not in wanted:
                    continue
                if actual != pairs[path.stem]['source_sha256']:
                    receipt['mismatched_generated_outputs'].append({
                        'generator': name, 'module': path.stem, 'actual': actual,
                        'expected': pairs[path.stem]['source_sha256']})
                    continue
                target = output / path.name
                if target.is_symlink() or (target.exists() and digest(target) != actual):
                    raise ValueError(f'preserving conflicting existing output: {target}')
                if not target.exists():
                    with target.open('xb') as stream:
                        stream.write(path.read_bytes())
                receipt['matched_generated'][path.stem] = actual
            if index % 100 == 0:
                print(f'{index}/{len(base + rest)} generators completed', flush=True)
        receipt['still_missing'] = sorted(name for name in wanted
                                          if name not in receipt['matched_generated'])
        for relative, expected in inputs.items():
            if digest(ROOT / relative) != expected:
                raise ValueError(f'input changed during generation: {relative}')
        for name, expected in receipt['matched_generated'].items():
            if digest(output / (name + '.v')) != expected:
                raise ValueError(f'output changed during generation: {name}')
        if (receipt['still_missing'] or receipt['generator_failures']
                or receipt['mismatched_generated_outputs']):
            raise ValueError('incomplete source reconstruction; inspect receipt')
        receipt['success'] = True
    except Exception as error:
        receipt['error'] = f'{type(error).__name__}: {error}'
        raise
    finally:
        with args.receipt.open('x') as stream:
            json.dump(receipt, stream, indent=2)
            stream.write('\n')
    print(f'Reconstructed all {len(wanted)} expected source hashes; no proof acceptance.')


if __name__ == '__main__':
    main()
