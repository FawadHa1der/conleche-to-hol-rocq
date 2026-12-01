#!/usr/bin/env python3
"""Target-check actual hoist initialization and complete source target-emptiness decision.

This intermediate checkpoint reuses the recursive generic audit and the
previous entry audit's verified dependency chain. A final release still
requires an independent recursive audit of the complete end-to-end closure.
"""
import argparse
import json
import re
import shutil
import subprocess
from pathlib import Path

from verify_checker_entry import CATEGORIES, STANDARD_ROOTS, audit, digest, write_json

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent
SOURCE_TARGETS = ['AguaLHoistAny', 'AguaLHoistAnyMeaning', 'AguaLHoistTargetArray', 'SourceHoistTargetBounds', 'AguaLHoistTargetZero']
TARGETS = SOURCE_TARGETS + ['AguaCheckerHoistAny', 'AguaCheckerHoistAnySource', 'AguaCheckerHoistTargetZero']
GENERATORS = ['hoist_any_checker.py', 'hoist_any_source_checker.py', 'hoist_target_zero_checker.py']
CORRECTION = ROOT / 'verification/logs/x64-rec-required-mask-scope-correction.json'
IMPORT_CORRECTION = ROOT / 'verification/logs/x64-hoist-import-scope-correction.json'


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-prepare-relocation-checkpoint.json'
    generic = json.loads(generic_path.read_text())
    entry = json.loads(entry_path.read_text())
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit'] != 0:
        raise ValueError('generic base must have a successful recursive audit')
    if entry['audit_pending'] or entry['audit']['exit_code'] != 0 or not entry['audit']['all_four_assumption_categories_empty']:
        raise ValueError('prior entry base must have a successful independent audit')
    dependencies, bases = {}, []
    for label, directory, expected, checkpoint, log in [
        ('generic' + str(generic['module_count']), args.generic_base, generic['objects'], generic_path,
         ROOT / generic['kernel_log']),
        ('expression4866', args.expression_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-prepare-relocation-target-kernel.log'),

    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'expression4866' and digest(log) != entry['audit']['kernel_log_sha256']:
            raise ValueError('prior entry audit log changed')
        bases.append({'label': label, 'canonical_directory': str(directory),
                      'checkpoint': str(checkpoint.relative_to(ROOT)), 'checkpoint_sha256': digest(checkpoint),
                      'kernel_log': str(log.relative_to(ROOT)), 'kernel_log_sha256': digest(log),
                      'module_count': len(names)})
        for name in names:
            source, obj = directory / (name + '.v'), directory / (name + '.vo')
            hashes = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
            if any(hashes[k] != expected[name][k] for k in hashes):
                raise ValueError(f'canonical base bytes changed: {label}/{name}')
            if name in dependencies:
                if any(dependencies[name][k] != v for k, v in hashes.items()):
                    raise ValueError(f'base dependency identities disagree: {name}')
                dependencies[name]['audited_in'].append(label)
            else:
                dependencies[name] = dict(hashes, audited_in=[label])
                shutil.copy2(source, out / source.name)
                shutil.copy2(obj, out / obj.name)
    if len(dependencies) != generic['module_count'] + 2685:
        raise ValueError('expected generic modules plus 2685 audited concrete/scanner/source modules')
    import_correction = json.loads(IMPORT_CORRECTION.read_text())
    main_path = ROOT / import_correction['import_checkpoint']
    main = json.loads(main_path.read_text())
    if digest(main_path) != import_correction['import_checkpoint_sha256'] or main['module_count'] != 3070 or not main['status'].startswith('Passed full recursive') or main['assumption_categories'] != 'all four empty':
        raise ValueError('expected exact recursively audited main3070 source hoist closure')
    if digest(entry_path) != import_correction['prior_checkpoint_sha256'] or import_correction['prior_module_count'] != 4866:
        raise ValueError('hoist import scope correction has wrong prior checkpoint')
    main_base = Path(main['retained_build'])
    main_log = ROOT / main['kernel_log']
    if digest(main_log) != main['kernel_log_sha256'] or not all(re.search(re.escape(c) + r'\s*<none>', main_log.read_text()) for c in CATEGORIES):
        raise ValueError('main3070 recursive audit log changed or has assumptions')
    main_names = list(import_correction['imported_modules'])
    if len(main_names) != 12 or import_correction['import_module_count'] != 12 or set(main_names) & set(dependencies):
        raise ValueError('twelve hoist imports must be additional to prior4866')
    for name in main_names:
        expected = main['objects'][name]
        if expected != import_correction['imported_modules'][name]:
            raise ValueError('source-hoist import correction identity changed: ' + name)
        source, obj = main_base / (name + '.v'), main_base / (name + '.vo')
        hashes = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
        if hashes != expected or digest(ROOT / 'rocq' / (name + '.v')) != hashes['source_sha256']:
            raise ValueError('source-hoist imported bytes differ from main3070: ' + name)
        dependencies[name] = dict(hashes, audited_in=['main3070-source-hoist'])
        shutil.copy2(source, out / source.name)
        shutil.copy2(obj, out / obj.name)
    imported_closure = {}
    for name in main_names:
        imports = [dep for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S) for dep in block.split()]
        imported_closure[name] = imports
        for dep in imports:
            if dep not in dependencies or any(dependencies[dep][key] != main['objects'][dep][key] for key in ['source_sha256','object_sha256']):
                raise ValueError('hoist import dependency does not retain main3070 identity: ' + name + '/' + dep)
    bases.append({'label': 'main3070-source-hoist', 'canonical_directory': str(main_base),
                  'checkpoint': str(main_path.relative_to(ROOT)), 'checkpoint_sha256': digest(main_path),
                  'kernel_log': main['kernel_log'], 'kernel_log_sha256': digest(main_log),
                  'module_count': len(main_names), 'audited_full_module_count': main['module_count'],
                  'imported_modules': main_names, 'imported_dependency_closure': imported_closure})
    if len(dependencies) != 4878:
        raise ValueError('expected prior4866 plus twelve explicitly imported source-hoist pairs')
    reproduced = out / 'reproduced'
    for script in GENERATORS:
        subprocess.run(['python3', str(SCRIPTS / script), str(reproduced)], check=True)
    for name in SOURCE_TARGETS:
        shutil.copy2(ROOT / 'rocq' / (name + '.v'), reproduced / (name + '.v'))
    targets = {}
    build_logs = '\n'.join((ROOT / name).read_text() for name in [
        'verification/logs/x64-hoist-scan-build.log',
        'verification/logs/checker-hoist-scan-build.log'])
    for name in TARGETS:
        source, obj = args.new_objects / (name + '.v'), args.new_objects / (name + '.vo')
        if digest(source) != digest(reproduced / source.name):
            raise ValueError(f'generated target source does not reproduce: {name}')
        targets[name] = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
        receipt = f"COMPILED {name} SOURCE {targets[name]['source_sha256']} OBJECT {targets[name]['object_sha256']}"
        if receipt not in build_logs.splitlines():
            raise ValueError(f'new target lacks a matching successful compilation receipt: {name}')
        shutil.copy2(source, out / source.name)
        shutil.copy2(obj, out / obj.name)
    coqlib = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    toolchain = {str(p): digest(p) for p in sorted(coqlib.rglob('*.vo'))}
    if toolchain != entry['installed_library_inventory']:
        raise ValueError('installed standard library differs from the audited prior entry inventory')
    correction = json.loads(CORRECTION.read_text())
    if correction['source_required_mask'] != 2046 or correction['checked_sufficient_mask'] != 2047:
        raise ValueError('wrong required-mask scope correction')
    for relative, expected in correction['files'].items():
        if digest(ROOT / relative) != expected:
            raise ValueError('scope-correction evidence changed: ' + relative)
    files = dict(entry['files'])
    for relative, old_hash in files.items():
        if digest(ROOT / relative) != old_hash:
            raise ValueError(f'prior concrete generator input changed: {relative}')
    for path in [generic_path, entry_path, main_path, main_log, IMPORT_CORRECTION, *(ROOT / "rocq" / (n + ".v") for n in main_names), Path(__file__), CORRECTION, ROOT / 'verification/logs/x64-hoist-scan-build.log', ROOT / 'verification/logs/checker-hoist-scan-build.log', *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    for name in TARGETS:
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S):
            for dependency in block.split():
                if dependency not in dependencies and dependency not in TARGETS:
                    raise ValueError('target has an unfrozen dependency: ' + name + '/' + dependency)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. The exact original hoist_any recursion returns the complete decision whether any actual target cell is nonzero and retains heap and caller locals. Physical target cells now realize the source optional-position list; the actual scan returns exactly the negation of SourceHoistTargets.empty, with no supplied expected answer. Original hoist_zero realizes the exact repeat-None target initializer. Source closure and outer scans prove every target remains a valid source position, and old marks at or before the current scan make pending agree with the actual zero-only test. Import-scope correction: twelve source-hoist modules were absent from prior4866; their exact recursively audited main3070 pairs and dependency closure are imported explicitly, neither attributed to4866 nor counted as fresh proof targets. The two immediate available-memory resource stops are retained in the bounded build log; neither claimed success. Full HN/HS memo/index and dependency-walk correspondence, physical stable bucket ordering, full ground-hoist/source preparation composition, arbitrary accepted raw-input reconstruction, compiler/ISA accepted-execution composition and final independent recursive audit remain open. full_port_complete remains false.',
        'import_scope_correction': {'path': str(IMPORT_CORRECTION.relative_to(ROOT)), 'sha256': digest(IMPORT_CORRECTION), 'prior_modules': 4866, 'imported_main3070_modules': 12, 'imported_dependency_closure': imported_closure},
        'scope_correction': {'path': str(CORRECTION.relative_to(ROOT)), 'sha256': digest(CORRECTION), 'source_required_mask': 2046, 'prior_sufficient_mask': 2047, 'exact_completion_theorem': 'AguaLFrontInductiveRecRequired.rec_seen_required'},
        'audit_kind': 'target-only with audited dependency reuse',
        'recursively_rechecked_standard_roots': STANDARD_ROOTS,
        'dependency_count': len(dependencies), 'target_modules': TARGETS,
        'canonical_object_root': str(out), 'bases': bases, 'files': files,
        'dependencies': dependencies, 'targets': targets,
        'installed_library_inventory': toolchain,
        'installed_library_scope': 'Same complete installed-library inventory as the prior audited entry snapshot; only imported objects are dependencies.',
        'rocq_version': subprocess.check_output(['coqc', '--version'], text=True).strip(),
        'audit_pending': True
    }
    write_json(out / 'checkpoint.json', manifest)
    write_json(out / 'modules.json', list(dependencies) + TARGETS)
    print(f'Frozen {len(dependencies)} audited dependencies and {len(TARGETS)} new targets at {out}.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generic-base', type=Path)
    parser.add_argument('--expression-base', type=Path)
    parser.add_argument('--generic-checkpoint', type=Path, default=SCRIPTS / 'front-line-rec-checkpoint.json')
    parser.add_argument('--new-objects', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--audit-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--rss-limit-kib', type=int, default=1258291)
    parser.add_argument('--available-floor-kib', type=int, default=2097152)
    args = parser.parse_args()
    if not args.audit_only:
        if not all([args.generic_base, args.expression_base, args.new_objects]):
            parser.error('preparation requires both audited bases and the new object directory')
        prepare(args)
    if not args.prepare_only:
        audit(args)
        manifest = json.loads((args.output / 'checkpoint.json').read_text())
        for relative, expected in manifest['files'].items():
            if digest(ROOT / relative) != expected:
                raise ValueError('live input changed during target audit: ' + relative)


if __name__ == '__main__':
    main()
