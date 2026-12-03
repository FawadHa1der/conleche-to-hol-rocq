#!/usr/bin/env python3
"""Regenerate pinned writer prerequisites; no compiler, kernel, or proof credit.

The historical accepted5684 checkpoint is an immutable source identity oracle,
not evidence that these freshly generated Linux sources have been checked.
Existing output files must match exactly and are never overwritten.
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

ROOT = Path(__file__).resolve().parents[2]
CHECKPOINT = ROOT / 'verification/x64/checker-typed-name-string-projection-checkpoint.json'
CHECKPOINT_SHA = '29e092855e613083e25bba4efc3be18712504b3565cddda538dd30a835b925b5'
GENERATORS = [
    'embed_checker.py', 'front_escape_loop_checker.py', 'front_str_put_checker.py',
    'front_scan_string_checker.py', 'front_string_scan_checker.py',
    'front_unescape_checker.py', 'front_escape_checker.py',
    'front_utf8_char_checker.py', 'front_utf8_valid_checker.py', 'front_utf8_checker.py',
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_inputs(checkpoint):
    scripts = ROOT / 'verification/x64'
    pending = [scripts / name for name in GENERATORS]
    inputs = {}
    while pending:
        path = pending.pop()
        relative = str(path.relative_to(ROOT))
        if relative in inputs:
            continue
        expected = checkpoint['files'].get(relative)
        if expected is None or digest(path) != expected:
            raise ValueError(f'generator/support source is not checkpoint-pinned: {relative}')
        inputs[relative] = expected
        for node in ast.walk(ast.parse(path.read_text())):
            names = []
            if isinstance(node, ast.Import):
                names = [item.name for item in node.names]
            elif isinstance(node, ast.ImportFrom) and node.module:
                names = [node.module]
            for name in names:
                local = scripts / (name + '.py')
                if local.is_file():
                    pending.append(local)
    for relative, expected in checkpoint['files'].items():
        if relative.startswith('con-agua-hol-light/artifact/'):
            path = ROOT / relative
            if digest(path) != expected:
                raise ValueError(f'checkpoint artifact differs: {relative}')
            inputs[relative] = expected
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, default=ROOT.parent / '.proof-native/linux-generated')
    parser.add_argument('--receipt', type=Path, required=True,
                        help='New immutable JSON receipt; an existing path is refused.')
    args = parser.parse_args()
    if args.receipt.exists():
        parser.error('receipt already exists')
    if digest(CHECKPOINT) != CHECKPOINT_SHA:
        raise ValueError('historical source checkpoint changed')
    checkpoint = json.loads(CHECKPOINT.read_text())
    pairs = {**checkpoint['dependencies'], **checkpoint['targets']}
    inputs = source_inputs(checkpoint)
    if args.output.is_symlink():
        raise ValueError('output cannot be a symlink')
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='conagua-source-recovery-', dir=output.parent))
    receipt = {
        'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'scope': 'source reconstruction only; no compiler/kernel execution or acceptance',
        'full_port_complete': False, 'checkpoint': str(CHECKPOINT.relative_to(ROOT)),
        'checkpoint_sha256': CHECKPOINT_SHA, 'input_sha256': inputs,
        'staging_directory': str(work), 'output_directory': str(output),
        'commands': [], 'generated': {}, 'success': False,
    }
    try:
        for name in GENERATORS:
            command = [sys.executable, str(ROOT / 'verification/x64' / name)]
            if name == 'embed_checker.py':
                command.append(str(ROOT / 'con-agua-hol-light/artifact/staged'))
            command.append(str(work))
            result = subprocess.run(command, cwd=ROOT, text=True, capture_output=True)
            receipt['commands'].append({'argv': command, 'exit_code': result.returncode,
                                        'stdout': result.stdout, 'stderr': result.stderr})
            if result.returncode:
                raise RuntimeError(f'source generator failed: {name}')
        generated = sorted(work.glob('*.v'))
        if len(generated) != 129:
            raise ValueError(f'expected 129 generated sources, received {len(generated)}')
        for path in generated:
            actual = digest(path)
            if path.stem not in pairs or pairs[path.stem]['source_sha256'] != actual:
                raise ValueError(f'generated source does not match checkpoint: {path.name}')
            target = output / path.name
            if target.exists() and (target.is_symlink() or digest(target) != actual):
                raise ValueError(f'preserving conflicting existing output: {target}')
            receipt['generated'][path.name] = actual
        for path in generated:
            target = output / path.name
            if not target.exists():
                with target.open('xb') as stream:
                    stream.write(path.read_bytes())
            if digest(target) != receipt['generated'][path.name]:
                raise ValueError(f'published source differs: {target}')
        receipt['success'] = True
    except Exception as error:
        receipt['error'] = f'{type(error).__name__}: {error}'
        raise
    finally:
        with args.receipt.open('x') as stream:
            json.dump(receipt, stream, indent=2)
            stream.write('\n')
    print(f'Reconstructed 129 checkpoint-identical sources at {output}; no proof acceptance.')


if __name__ == '__main__':
    main()
