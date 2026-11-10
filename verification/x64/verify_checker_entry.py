#!/usr/bin/env python3
"""Freeze and target-check new entry proofs with previously audited objects.

This is an intermediate, target-only audit, NOT a recursive closure audit.
The two dependency directories must be the unchanged successful 830-module
generic and 1100-module concrete audit snapshots. Their exact source/object
bytes, the installed Rocq library inventory, and new source/object bytes are
recorded. A final end-to-end release still needs a full recursive audit.
"""
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent
NEW = ['AguaCheckerCallExecution', 'AguaCheckerModeCode',
       'AguaCheckerModeLink', 'AguaCheckerModeSource', 'AguaCheckerModeExecution']
GENERATORS = ['entry_checker.py', 'mode_checker.py', 'mode_execution_checker.py']
# Rechecking these standard implementations discharges private module fields
# that coqchk otherwise reports as abstract assumptions under -norec.
STANDARD_ROOTS = ['Stdlib.Arith.PeanoNat', 'Corelib.ssr.ssrunder']
CATEGORIES = ('Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(value, indent=2) + '\n')
    temporary.replace(path)


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_manifest = SCRIPTS / 'abi-mode-checkpoint.json'
    concrete_manifest = SCRIPTS / 'checker-source-checkpoint.json'
    generic = json.loads(generic_manifest.read_text())
    concrete = json.loads(concrete_manifest.read_text())
    if generic['module_count'] != 830 or generic['audit']['exit_code'] != 0:
        raise ValueError('expected successfully audited generic 830 checkpoint')
    if concrete['generic_module_count'] + concrete['generated_module_count'] != 1100:
        raise ValueError('expected concrete 1100 checkpoint')
    expected = {Path(name).name: sha for name, sha in generic['files'].items() if name.endswith('.v')}
    expected.update({Path(name).name: sha for name, sha in concrete['generated'].items()})
    bases = []
    dependencies = {}
    for label, directory, count, checkpoint, log in [
            ('generic830', args.generic_base, 830, generic_manifest,
             ROOT / generic['kernel_log']),
            ('concrete1100', args.concrete_base, 1100, concrete_manifest,
             ROOT / concrete['kernel_log'])]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(names) != count or len(set(names)) != count:
            raise ValueError(f'incorrect {label} module inventory')
        log_text = log.read_text()
        for category in CATEGORIES:
            if not re.search(re.escape(category) + r'\s*<none>', log_text):
                raise ValueError(f'{label} lacks an empty {category} audit result')
        bases.append({'label': label, 'canonical_directory': str(directory),
                      'checkpoint': str(checkpoint.relative_to(ROOT)),
                      'checkpoint_sha256': digest(checkpoint),
                      'kernel_log': str(log.relative_to(ROOT)), 'kernel_log_sha256': digest(log),
                      'module_count': count})
        for name in names:
            source, obj = directory / (name + '.v'), directory / (name + '.vo')
            hashes = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
            if hashes['source_sha256'] != expected[name + '.v']:
                raise ValueError(f'{label}: source differs from audited manifest: {name}')
            if name in dependencies:
                if any(dependencies[name][key] != val for key, val in hashes.items()):
                    raise ValueError(f'audited snapshots disagree on source/object identity: {name}')
                dependencies[name]['audited_in'].append(label)
            else:
                dependencies[name] = dict(hashes, audited_in=[label])
                shutil.copy2(source, out / source.name)
                shutil.copy2(obj, out / obj.name)
    if len(dependencies) != 1126:
        raise ValueError('expected 830 generic plus 296 concrete dependency modules')
    generated = out / 'reproduced'
    for script in GENERATORS:
        subprocess.run(['python3', str(SCRIPTS / script), str(generated)], check=True)
    targets = {}
    for name in NEW:
        source, obj = args.new_objects / (name + '.v'), args.new_objects / (name + '.vo')
        if digest(source) != digest(generated / source.name):
            raise ValueError(f'new source does not reproduce: {name}')
        targets[name] = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
        shutil.copy2(source, out / source.name)
        shutil.copy2(obj, out / obj.name)
    # Inventory all installed library objects, a conservative superset of the
    # standard-library dependencies checked in the preceding recursive audits.
    # This is provenance, not a claim that every unimported library was audited.
    coqlib = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    toolchain = {}
    for path in sorted(coqlib.rglob('*.vo')):
        toolchain[str(path)] = digest(path)
    files = dict(concrete['files'])
    for path in [generic_manifest, concrete_manifest, Path(__file__),
                 *(SCRIPTS / name for name in GENERATORS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    manifest = {
        'scope': 'Target-only independent kernel audit of five exact setup/stage-A entry and dispatch proofs, reusing byte-frozen dependencies from successful recursive generic830 and concrete1100 audits. The complete sequential driver, staged arena/checker semantics and final HOL/Rocq end-to-end theorem remain open.',
        'audit_kind': 'target-only with audited dependency reuse',
        'recursively_rechecked_standard_roots': STANDARD_ROOTS,
        'dependency_count': len(dependencies), 'target_modules': NEW,
        'canonical_object_root': str(out), 'bases': bases, 'files': files,
        'dependencies': dependencies, 'targets': targets,
        'installed_library_inventory': toolchain,
        'installed_library_scope': 'All installed .vo files, an inventory superset; only imported dependencies are used. Prior recursive coqchk checked imported dependencies and the new audit enforces dependency identities.',
        'rocq_version': subprocess.check_output(['coqc', '--version'], text=True).strip(),
        'audit_pending': True,
    }
    write_json(out / 'checkpoint.json', manifest)
    write_json(out / 'modules.json', list(dependencies) + NEW)
    print(f'Frozen {len(dependencies)} audited dependencies and {len(NEW)} new targets at {out}.', flush=True)


def audit(args):
    out = args.output.resolve()
    manifest = json.loads((out / 'checkpoint.json').read_text())
    for name, item in {**manifest['dependencies'], **manifest['targets']}.items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            if digest(out / (name + suffix)) != item[key]:
                raise ValueError(f'frozen file changed: {name}{suffix}')
    for path, sha in manifest['installed_library_inventory'].items():
        if digest(Path(path)) != sha:
            raise ValueError(f'installed dependency changed: {path}')
    cmd = ['coqchk', '-silent', '-o', '-R', str(out), 'ConLeche',
           *manifest['recursively_rechecked_standard_roots']]
    for name in manifest['target_modules']:
        cmd += ['-norec', 'ConLeche.' + name]
    peak = 0
    minimum = None
    start = time.monotonic()
    log_path = out / 'kernel.log'
    with log_path.open('w', buffering=1) as log:
        print('TARGET-ONLY AUDIT WITH FROZEN PREVIOUSLY RECURSIVELY AUDITED DEPENDENCIES', file=log)
        print('Exact command: ' + ' '.join(cmd), file=log)
        process = subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT)
        while process.poll() is None:
            try:
                status = Path(f'/proc/{process.pid}/status').read_text()
                match = re.search(r'^VmRSS:\s*(\d+)', status, re.M)
                if match:
                    peak = max(peak, int(match.group(1)))
                mem = Path('/proc/meminfo').read_text()
                available = int(re.search(r'^MemAvailable:\s*(\d+)', mem, re.M).group(1))
                minimum = available if minimum is None else min(minimum, available)
                if peak > args.rss_limit_kib or available < args.available_floor_kib:
                    process.terminate()
                    print('RESOURCE LIMIT: audit terminated, no success claimed.', file=log)
            except FileNotFoundError:
                pass
            time.sleep(0.2)
        elapsed = round(time.monotonic() - start, 2)
        print(f'Exit {process.returncode}; seconds {elapsed}; peak RSS KiB {peak}; minimum available KiB {minimum}', file=log)
    manifest['audit'] = {'exit_code': process.returncode, 'seconds': elapsed,
                         'peak_rss_kib': peak, 'minimum_available_kib': minimum,
                         'command': cmd, 'kernel_log_sha256': digest(log_path)}
    log_text = log_path.read_text()
    empty_categories = all(re.search(re.escape(category) + r'\s*<none>', log_text)
                           for category in CATEGORIES)
    manifest['audit']['all_four_assumption_categories_empty'] = empty_categories
    manifest['audit_pending'] = process.returncode != 0 or not empty_categories
    write_json(out / 'checkpoint.json', manifest)
    if manifest['audit_pending']:
        raise SystemExit(f'Target audit failed: {log_path}')
    print(f'PASS target-only audit; recursive dependencies reused: {log_path}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generic-base', type=Path)
    parser.add_argument('--concrete-base', type=Path)
    parser.add_argument('--new-objects', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--audit-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--rss-limit-kib', type=int, default=5505024)
    parser.add_argument('--available-floor-kib', type=int, default=1048576)
    args = parser.parse_args()
    if not args.audit_only:
        if not all([args.generic_base, args.concrete_base, args.new_objects]):
            parser.error('preparation requires all three input directories')
        prepare(args)
    if not args.prepare_only:
        audit(args)


if __name__ == '__main__':
    main()
