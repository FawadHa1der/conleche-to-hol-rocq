#!/usr/bin/env python3
"""Rebuild exactly the scanner descendants after the hint error-suffix fix.

The old checkpoint remains immutable. Unaffected objects are reused byte for
byte, corrected main scanner objects come from a new recursive audit, and all
affected x64 descendants are rebuilt and independently target-checked.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

from verify_checker_entry import CATEGORIES, STANDARD_ROOTS, audit, digest, write_json

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent


def imports(source):
    return [name for block in re.findall(r'From ConLeche Require Import(.*?)\.', source, re.S)
            for name in block.split()]


def clean_report(log):
    return all(re.search(re.escape(category) + r'\s*<none>', log.read_text())
               for category in CATEGORIES)


def compile_target(out, name, log, args):
    command = ['coqc', '-time', '-R', str(out), 'ConLeche', str(out / (name + '.v'))]
    start, peak, minimum = time.monotonic(), 0, None
    print('CHECK', name, file=log, flush=True)
    process = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT,
                               env={**os.environ, 'OCAMLRUNPARAM': 'o=20'})
    while process.poll() is None:
        try:
            status = Path(f'/proc/{process.pid}/status').read_text()
            rss = int(re.search(r'^VmRSS:\s*(\d+)', status, re.M).group(1))
            available = int(re.search(r'^MemAvailable:\s*(\d+)',
                                     Path('/proc/meminfo').read_text(), re.M).group(1))
            peak = max(peak, rss)
            minimum = available if minimum is None else min(minimum, available)
            if rss > args.compile_rss_limit_kib or available < args.available_floor_kib or time.monotonic() - start > 30:
                print('RESOURCE_STOP', name, rss, available, file=log, flush=True)
                process.kill()
        except FileNotFoundError:
            pass
        time.sleep(.05)
    result = {'module': name, 'exit_code': process.wait(), 'seconds': round(time.monotonic() - start, 2),
              'peak_rss_kib': peak, 'minimum_available_kib': minimum}
    print(json.dumps(result), file=log, flush=True)
    print('COMPILE', name, result['exit_code'], flush=True)
    if result['exit_code']:
        raise RuntimeError('rebase compilation failed: ' + name)
    return result


def prepare(args):
    old_path = SCRIPTS / 'checker-front-string-bounds-checkpoint.json'
    old = json.loads(old_path.read_text())
    old_base = Path(old['canonical_object_root'])
    old_log = ROOT / 'verification/logs/checker-front-string-bounds-target-kernel.log'
    if old['audit_pending'] or old['audit']['exit_code'] or not old['audit']['all_four_assumption_categories_empty']:
        raise ValueError('old combined closure lacks a successful audit')
    if digest(old_log) != old['audit']['kernel_log_sha256'] or not clean_report(old_log):
        raise ValueError('historical audit report changed')
    main_path = args.main_checkpoint.resolve()
    main = json.loads(main_path.read_text())
    if not main['status'].startswith('Passed full recursive') or main['assumption_categories'] != 'all four empty':
        raise ValueError('corrected main closure has not passed its recursive audit')
    main_base, main_log = Path(main['retained_build']), ROOT / main['kernel_log']
    if digest(main_log) != main['kernel_log_sha256'] or not clean_report(main_log):
        raise ValueError('corrected recursive audit report changed')
    if "| (34 :: p') as p =>" not in (main_base / 'Scan.v').read_text():
        raise ValueError('corrected hint error-suffix alias is missing')
    expected = {**old['dependencies'], **old['targets']}
    names = json.loads((old_base / 'modules.json').read_text())
    if len(names) != 2355 or len(set(names)) != 2355 or set(names) != set(expected):
        raise ValueError('wrong historical module inventory')
    deps = {}
    for name in names:
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            if digest(old_base / (name + suffix)) != expected[name][key]:
                raise ValueError('historical bytes changed: ' + name + suffix)
        deps[name] = imports((old_base / (name + '.v')).read_text())
    affected = {'Scan'}
    while True:
        expanded = affected | {name for name in names if any(dep in affected for dep in deps[name])}
        if expanded == affected:
            break
        affected = expanded
    main_names = [name for name in names if name in affected and name in main['objects']]
    targets = [name for name in names if name in affected and name not in main['objects']]
    if len(affected) != 41 or len(main_names) != 17 or len(targets) != 24:
        raise ValueError('unexpected corrected dependency closure')
    ordered = []
    def visit(name):
        if name in ordered or name not in targets:
            return
        for dep in deps[name]:
            visit(dep)
        ordered.append(name)
    for name in targets:
        visit(name)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    dependencies, replacements = {}, {}
    for name in names:
        if name in targets:
            shutil.copy2(old_base / (name + '.v'), out / (name + '.v'))
            continue
        source = main_base if name in main_names else old_base
        hashes = {key: digest(source / (name + suffix)) for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]}
        if name in main_names:
            if hashes != main['objects'][name] or digest(ROOT / 'rocq' / (name + '.v')) != hashes['source_sha256']:
                raise ValueError('corrected main identity changed: ' + name)
            if name != 'Scan' and hashes['source_sha256'] != expected[name]['source_sha256']:
                raise ValueError('unexpected additional scanner source edit: ' + name)
            replacements[name] = {'prior': expected[name], 'corrected': hashes}
        dependencies[name] = dict(hashes, audited_in=['corrected main' if name in main_names else 'historical2355'])
        for suffix in ['.v', '.vo']:
            shutil.copy2(source / (name + suffix), out / (name + suffix))
    library = {str(p): digest(p) for p in sorted(Path(subprocess.check_output(['coqc', '-where'], text=True).strip()).rglob('*.vo'))}
    if library != old['installed_library_inventory']:
        raise ValueError('installed standard library changed')
    files = dict(old['files'])
    for relative, previous in files.items():
        if relative == 'rocq/Scan.v':
            files[relative] = main['objects']['Scan']['source_sha256']
        elif digest(ROOT / relative) != previous:
            raise ValueError('unrelated audited live input changed: ' + relative)
    for path in [old_path, main_path, Path(__file__)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    compiled = []
    with (out / 'compile.log').open('w', buffering=1) as log:
        for name in ordered:
            compiled.append(compile_target(out, name, log, args))
    target_hashes = {name: {'source_sha256': digest(out / (name + '.v')), 'object_sha256': digest(out / (name + '.vo'))}
                     for name in ordered}
    manifest = {
        'scope': 'Target-only corrected scanner rebase of the historical2355 string-size and physical pool-output checkpoint. All2314 unaffected source/object pairs are reused exactly;17 corrected main scanner objects come from the new full recursive audit;24 affected x64 source/literal descendants are recompiled and independently kernel-checked. The hint error suffix now includes its opening quote exactly as upstream. All prior local theorem restrictions, remaining whole-string equality, initial capacity, global arena, initialization and whole-checker acceptance gaps remain explicit.',
        'audit_kind': 'target-only with audited dependency reuse and exact corrected dependency replacement',
        'recursively_rechecked_standard_roots': STANDARD_ROOTS,
        'dependency_count': len(dependencies), 'target_modules': ordered,
        'canonical_object_root': str(out), 'files': files,
        'dependencies': dependencies, 'targets': target_hashes,
        'changed_main_objects': replacements,
        'unchanged_object_count': len(names) - len(affected),
        'bases': [
            {'label': 'historical2355', 'canonical_directory': str(old_base), 'checkpoint': str(old_path.relative_to(ROOT)),
             'checkpoint_sha256': digest(old_path), 'kernel_log': str(old_log.relative_to(ROOT)), 'kernel_log_sha256': digest(old_log)},
            {'label': 'corrected-main', 'canonical_directory': str(main_base), 'checkpoint': str(main_path.relative_to(ROOT)),
             'checkpoint_sha256': digest(main_path), 'kernel_log': str(main_log.relative_to(ROOT)), 'kernel_log_sha256': digest(main_log),
             'audited_full_module_count': main['module_count'], 'imported_modules': main_names}],
        'compile_results': compiled, 'compile_log_sha256': digest(out / 'compile.log'),
        'installed_library_inventory': library,
        'installed_library_scope': old['installed_library_scope'],
        'rocq_version': subprocess.check_output(['coqc', '--version'], text=True).strip(), 'audit_pending': True}
    write_json(out / 'checkpoint.json', manifest)
    write_json(out / 'modules.json', list(dependencies) + ordered)
    print('FROZEN corrected2355:', len(dependencies), 'audited dependencies,', len(ordered), 'rebuilt targets.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--main-checkpoint', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--audit-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--compile-rss-limit-kib', type=int, default=524288)
    parser.add_argument('--rss-limit-kib', type=int, default=1258291)
    parser.add_argument('--available-floor-kib', type=int, default=2097152)
    args = parser.parse_args()
    if not args.audit_only:
        if not args.main_checkpoint:
            parser.error('preparation requires the corrected audited main checkpoint')
        prepare(args)
    if not args.prepare_only:
        audit(args)
        manifest = json.loads((args.output / 'checkpoint.json').read_text())
        for relative, expected in manifest['files'].items():
            if digest(ROOT / relative) != expected:
                raise ValueError('live input changed during corrected audit: ' + relative)


if __name__ == '__main__':
    main()
