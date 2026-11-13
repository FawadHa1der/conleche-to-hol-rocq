#!/usr/bin/env python3
"""Audit unrestricted frontend insertion with exact audited dependency reuse."""
import argparse
import json
import re
import shutil
import subprocess
from pathlib import Path
from verify_checker_entry import CATEGORIES, STANDARD_ROOTS, audit, digest, write_json

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent
TARGET = 'AguaLFrontSourcePutGeneral'


def prepare(args):
    out = args.output.resolve()
    out.mkdir()
    generic_path = args.generic_checkpoint.resolve()
    source_path = SCRIPTS / 'front-source-ids-checkpoint.json'
    generic = json.loads(generic_path.read_text())
    source = json.loads(source_path.read_text())
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit']:
        raise ValueError('generic recursive audit has not passed')
    if source['audit_pending'] or source['audit']['exit_code'] or not source['audit']['all_four_assumption_categories_empty']:
        raise ValueError('prior exact Frontend source audit has not passed')
    dependencies, bases = {}, []
    for label, directory, expected, checkpoint, log in [
        ('generic' + str(generic['module_count']), Path(generic['canonical_object_root']), generic['objects'], generic_path,
         ROOT / generic['kernel_log']),
        ('source1715', Path(source['canonical_object_root']), {**source['dependencies'], **source['targets']}, source_path,
         ROOT / 'verification/logs/x64-front-source-ids-kernel.log')]:
        names = json.loads((directory / 'modules.json').read_text())
        if len(names) != len(set(names)) or set(names) != set(expected):
            raise ValueError(f'wrong module inventory: {label}')
        if not all(re.search(re.escape(c) + r'\s*<none>', log.read_text()) for c in CATEGORIES):
            raise ValueError(f'nonempty prior assumption category: {label}')
        if label == 'source1715' and digest(log) != source['audit']['kernel_log_sha256']:
            raise ValueError('prior source audit log changed')
        bases.append({'label': label, 'canonical_directory': str(directory), 'module_count': len(names),
                      'checkpoint': str(checkpoint.relative_to(ROOT)), 'checkpoint_sha256': digest(checkpoint),
                      'kernel_log': str(log.relative_to(ROOT)), 'kernel_log_sha256': digest(log)})
        for name in names:
            hashes = {key: digest(directory / (name + suffix)) for suffix, key in
                      [('.v', 'source_sha256'), ('.vo', 'object_sha256')]}
            if any(hashes[k] != expected[name][k] for k in hashes):
                raise ValueError(f'prior object bytes changed: {label}/{name}')
            if name in dependencies:
                if any(dependencies[name][k] != v for k, v in hashes.items()):
                    raise ValueError(f'dependency identities differ: {name}')
                dependencies[name]['audited_in'].append(label)
            else:
                dependencies[name] = dict(hashes, audited_in=[label])
                for suffix in ['.v', '.vo']:
                    shutil.copy2(directory / (name + suffix), out / (name + suffix))
    if len(dependencies) != generic['module_count'] + 10:
        raise ValueError('expected generic plus exact nine Frontend imports and previous source target')
    live = ROOT / 'rocq' / (TARGET + '.v')
    if digest(live) != digest(args.new_objects / live.name):
        raise ValueError('compiled target source does not match live source')
    targets = {TARGET: {'source_sha256': digest(live), 'object_sha256': digest(args.new_objects / (TARGET + '.vo'))}}
    for suffix in ['.v', '.vo']:
        shutil.copy2(args.new_objects / (TARGET + suffix), out / (TARGET + suffix))
    library = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    libraries = {str(p): digest(p) for p in sorted(library.rglob('*.vo'))}
    if libraries != source['installed_library_inventory']:
        raise ValueError('installed library identities changed')
    files = dict(source['files'])
    for relative, expected in files.items():
        if digest(ROOT / relative) != expected:
            raise ValueError(f'prior source input changed: {relative}')
    for path in [generic_path, source_path, Path(__file__), live]:
        files[str(path.relative_to(ROOT))] = digest(path)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Complete successful actual frontend ID insertion, including sparse growth and rehash, implements Frontend.table_get with the precise cons update and no NoGrow hypothesis. Subsequent successful reads recover the inserted value or the unchanged original meaning of a different ID. Word handles and successful execution premises remain explicit; semantic handle interpretation and complete parser/checker acceptance are separate.',
        'audit_kind': 'target-only with audited dependency reuse', 'canonical_object_root': str(out),
        'recursively_rechecked_standard_roots': STANDARD_ROOTS, 'dependency_count': len(dependencies),
        'target_modules': [TARGET], 'dependencies': dependencies, 'targets': targets, 'bases': bases, 'files': files,
        'installed_library_inventory': libraries, 'audit_pending': True,
        'rocq_version': subprocess.check_output(['coqc', '--version'], text=True).strip()}
    write_json(out / 'checkpoint.json', manifest)
    write_json(out / 'modules.json', list(dependencies) + [TARGET])
    print(f'Frozen {len(dependencies)} audited dependencies and complete source put/get target.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generic-checkpoint', type=Path, default=SCRIPTS / 'front-put-general-checkpoint.json')
    parser.add_argument('--new-objects', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--rss-limit-kib', type=int, default=1258291)
    parser.add_argument('--available-floor-kib', type=int, default=2097152)
    args = parser.parse_args()
    prepare(args)
    audit(args)


if __name__ == '__main__':
    main()
