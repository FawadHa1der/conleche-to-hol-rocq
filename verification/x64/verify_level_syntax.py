#!/usr/bin/env python3
"""Recursively check the exact Syntax specialization of the finite level graph.

The isolated build copies exact source/object pairs from the generic x64
snapshot and the main checker's Syntax/SetTheory objects. The target's whole
import closure is rechecked recursively; no -norec dependency shortcut is used.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]
CATEGORIES = ['Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:']
TARGET = 'AguaLArenaLevelSyntax'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def run(command, log, rss_limit=1572864):
    start, peak, minimum = time.monotonic(), 0, 10**20
    with log.open('w', buffering=1) as output:
        print('Exact command: ' + ' '.join(command), file=output)
        process = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT,
                                   env={**os.environ, 'OCAMLRUNPARAM': 'o=20'})
        while process.poll() is None:
            try:
                status = Path('/proc', str(process.pid), 'status').read_text().splitlines()
                rss = next(int(x.split()[1]) for x in status if x.startswith('VmRSS:'))
                mem = Path('/proc/meminfo').read_text().splitlines()
                available = next(int(x.split()[1]) for x in mem if x.startswith('MemAvailable:'))
                peak, minimum = max(peak, rss), min(minimum, available)
                if rss > rss_limit or available < 2097152:
                    print('RESOURCE_STOP', rss, available, file=output, flush=True)
                    process.kill()
            except (FileNotFoundError, StopIteration):
                pass
            time.sleep(.05)
        result = {'exit_code': process.wait(), 'seconds': round(time.monotonic() - start, 2),
                  'peak_rss_kib': peak, 'minimum_available_kib': minimum, 'command': command}
        print('RESULT ' + json.dumps(result), file=output)
    if result['exit_code']:
        raise RuntimeError(f'failed command; see {log}')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--generic-checkpoint', type=Path,
                        default=ROOT / 'verification/x64/level-graph-checkpoint.json')
    parser.add_argument('--main-checkpoint', type=Path,
                        default=ROOT / 'verification/logs/rocq-actual-nested-call-walk-checkpoint.json')
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir()
    generic = json.loads(args.generic_checkpoint.read_text())
    main_record = json.loads(args.main_checkpoint.read_text())
    recorded_sources = json.loads((ROOT / 'verification/RESULTS.json').read_text())['latest_rocq_source_sha256']
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit']:
        raise ValueError('generic recursive audit is not complete')
    generic_base, main_base = Path(generic['canonical_object_root']), Path(main_record['retained_build'])
    main_log = ROOT / main_record['kernel_log']
    if digest(main_log) != main_record['kernel_log_sha256']:
        raise ValueError('main audit log identity changed')
    for path in [ROOT / generic['kernel_log'], main_log]:
        if not all(re.search(re.escape(c) + r'\s*<none>', path.read_text()) for c in CATEGORIES):
            raise ValueError('nonempty assumption category in a source audit')
    objects = {}
    for name, hashes in generic['objects'].items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            source = generic_base / (name + suffix)
            if digest(source) != hashes[key]:
                raise ValueError(f'generic snapshot identity changed: {source}')
            shutil.copy2(source, out / source.name)
        objects[name] = dict(hashes, origin='generic recursively audited snapshot')
    for name in ['SetTheory', 'Syntax']:
        source, obj = main_base / (name + '.v'), main_base / (name + '.vo')
        expected = recorded_sources['rocq/' + name + '.v']
        if digest(source) != expected or digest(ROOT / 'rocq' / source.name) != expected:
            raise ValueError(f'main source identity changed: {name}')
        objects[name] = {'source_sha256': digest(source), 'object_sha256': digest(obj),
                         'origin': 'canonical main snapshot; target import closure rechecked recursively'}
        shutil.copy2(source, out / source.name)
        shutil.copy2(obj, out / obj.name)
    target_source = ROOT / 'rocq' / (TARGET + '.v')
    shutil.copy2(target_source, out / target_source.name)
    inputs = [Path(__file__), target_source, args.generic_checkpoint, args.main_checkpoint,
              ROOT / generic['kernel_log'], main_log, ROOT / 'rocq/SetTheory.v', ROOT / 'rocq/Syntax.v']
    files = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    compile_log, kernel_log = out / 'compile.log', out / 'kernel.log'
    compiled = run(['coqc', '-time', '-R', str(out), 'ConLeche', str(out / target_source.name)], compile_log)
    checked = run(['coqchk', '-silent', '-o', '-R', str(out), 'ConLeche', 'ConLeche.' + TARGET], kernel_log)
    if not all(re.search(re.escape(c) + r'\s*<none>', kernel_log.read_text()) for c in CATEGORIES):
        raise ValueError('target recursive audit has a nonempty assumption category')
    for relative, old_hash in files.items():
        if digest(ROOT / relative) != old_hash:
            raise ValueError(f'live input changed during audit: {relative}')
    for name, hashes in objects.items():
        if digest(out / (name + '.v')) != hashes['source_sha256'] or digest(out / (name + '.vo')) != hashes['object_sha256']:
            raise ValueError(f'frozen dependency changed during audit: {name}')
    target = {'source_sha256': digest(out / (TARGET + '.v')), 'object_sha256': digest(out / (TARGET + '.vo'))}
    library = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    manifest = {'scope': 'Exact bijective specialization to Syntax.Name/Level and physical recursive hasParam. Local row equations, physical counters/columns and a name decoder remain explicit; whole arena preservation and checker acceptance are not claimed.',
                'audit_kind': 'full recursive target import closure', 'target': TARGET,
                'canonical_object_root': str(out), 'dependency_snapshot_count': len(objects),
                'generic_base': str(generic_base), 'main_base': str(main_base),
                'main_source_hashes': {n: recorded_sources['rocq/' + n + '.v'] for n in ['SetTheory', 'Syntax']},
                'files': files, 'dependencies': objects, 'targets': {TARGET: target},
                'compile': compiled, 'audit': checked,
                'kernel_log_sha256': digest(kernel_log), 'all_four_assumption_categories_empty': True,
                'installed_library_inventory': {str(p): digest(p) for p in sorted(library.rglob('*.vo'))}}
    save(out / 'checkpoint.json', manifest)
    save(out / 'modules.json', list(objects) + [TARGET])
    save(ROOT / 'verification/x64/level-syntax-checkpoint.json', manifest)
    shutil.copy2(compile_log, ROOT / 'verification/logs/x64-level-syntax-build.log')
    shutil.copy2(kernel_log, ROOT / 'verification/logs/x64-level-syntax-kernel.log')
    print('PASS exact Syntax specialization; full recursive target closure:', checked, flush=True)


if __name__ == '__main__':
    main()
