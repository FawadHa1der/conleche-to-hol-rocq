#!/usr/bin/env python3
"""Target-check exact semantic ID operations and actual frontend initialization.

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
SOURCE_TARGETS = ['AguaLFrontDecodedIds', 'AguaLFrontDecodedCalls', 'AguaLFrontNameMeaning', 'AguaLFrontNameTable', 'AguaLFrontLevelMeaning', 'AguaLFrontLevelTable', 'AguaLFrontNameTableFrame']
TARGETS = ['AguaLFrontDecodedIds', 'AguaLFrontDecodedCalls', 'AguaLFrontNameMeaning', 'AguaLFrontNameTable', 'AguaLFrontLevelMeaning', 'AguaLFrontLevelTable', 'AguaLFrontNameTableFrame', 'AguaCheckerFrontDecoded', 'AguaCheckerFrontTableFrames', 'AguaCheckerFrontInitTables', 'AguaCheckerFrontInitialBindings']
GENERATORS = ['front_decoded_checker.py', 'front_table_frames_checker.py', 'front_init_tables_checker.py', 'front_initial_bindings_checker.py']


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-front-put-general-checkpoint.json'
    generic = json.loads(generic_path.read_text())
    entry = json.loads(entry_path.read_text())
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit'] != 0:
        raise ValueError('generic base must have a successful recursive audit')
    if entry['audit_pending'] or entry['audit']['exit_code'] != 0 or not entry['audit']['all_four_assumption_categories_empty']:
        raise ValueError('prior entry base must have a successful independent audit')
    syntax_path = SCRIPTS / 'front-source-put-general-checkpoint.json'
    syntax = json.loads(syntax_path.read_text())
    if syntax['audit']['exit_code'] or not syntax['audit']['all_four_assumption_categories_empty']:
        raise ValueError('exact source-ID base must have a successful recursive audit')
    dependencies, bases = {}, []
    for label, directory, expected, checkpoint, log in [
        ('generic' + str(generic['module_count']), args.generic_base, generic['objects'], generic_path,
         ROOT / generic['kernel_log']),
        ('frontput2182', args.driver_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-front-put-general-target-kernel.log'),
        ('source1775', Path(syntax['canonical_object_root']), {**syntax['dependencies'], **syntax['targets']}, syntax_path,
         ROOT / 'verification/logs/x64-front-source-put-general-kernel.log')
    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'frontput2182' and digest(log) != entry['audit']['kernel_log_sha256']:
            raise ValueError('prior entry audit log changed')
        if label == 'source1775' and digest(log) != syntax['audit']['kernel_log_sha256']:
            raise ValueError('exact source-ID audit log changed')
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
    if len(dependencies) != generic['module_count'] + 418:
        raise ValueError('expected generic modules plus 418 concrete, Syntax and source-ID modules')
    reproduced = out / 'reproduced'
    for script in GENERATORS:
        subprocess.run(['python3', str(SCRIPTS / script), str(reproduced)], check=True)
    for name in SOURCE_TARGETS:
        shutil.copy2(ROOT / 'rocq' / (name + '.v'), reproduced / (name + '.v'))
    targets = {}
    for name in TARGETS:
        source, obj = args.new_objects / (name + '.v'), args.new_objects / (name + '.vo')
        if digest(source) != digest(reproduced / source.name):
            raise ValueError(f'generated target source does not reproduce: {name}')
        targets[name] = {'source_sha256': digest(source), 'object_sha256': digest(obj)}
        shutil.copy2(source, out / source.name)
        shutil.copy2(obj, out / obj.name)
    coqlib = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    toolchain = {str(p): digest(p) for p in sorted(coqlib.rglob('*.vo'))}
    if toolchain != entry['installed_library_inventory']:
        raise ValueError('installed standard library differs from the audited prior entry inventory')
    if syntax['installed_library_inventory'] != toolchain:
        raise ValueError('exact source-ID installed library inventory differs')
    files = dict(entry['files'])
    for relative, old_hash in syntax['files'].items():
        if relative in files and files[relative] != old_hash:
            raise ValueError(f'audited input identities disagree: {relative}')
        files[relative] = old_hash
    for relative, old_hash in files.items():
        if digest(ROOT / relative) != old_hash:
            raise ValueError(f'prior concrete generator input changed: {relative}')
    for path in [generic_path, entry_path, syntax_path, Path(__file__), *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Actual name/level get, fresh and put implement exact source Syntax values through finite physical name record/pool decoding and observed level graph stores. Both actual ID-family closures preserve the other complete table. The full actual front_init sequence establishes precisely the Name and Level fields of Frontend.StateD_init, with shared graph invariants and caller restoration. Concrete capacity-slot membership and loaded/presized heap initialization discharge the empty-table premises. Successful execution and capacity assumptions remain explicit; expression tables, stream parser, staged checker semantics and whole-program acceptance remain open.',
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
    parser.add_argument('--driver-base', type=Path)
    parser.add_argument('--generic-checkpoint', type=Path, default=SCRIPTS / 'front-semantic-checkpoint.json')
    parser.add_argument('--new-objects', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--audit-only', action='store_true')
    parser.add_argument('--prepare-only', action='store_true')
    parser.add_argument('--rss-limit-kib', type=int, default=1258291)
    parser.add_argument('--available-floor-kib', type=int, default=2097152)
    args = parser.parse_args()
    if not args.audit_only:
        if not all([args.generic_base, args.driver_base, args.new_objects]):
            parser.error('preparation requires both audited bases and the new object directory')
        prepare(args)
    if not args.prepare_only:
        audit(args)


if __name__ == '__main__':
    main()
