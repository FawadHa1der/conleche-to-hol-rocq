#!/usr/bin/env python3
"""Check the frontend Nat-ID target with exact recursively audited imports.

This is an intermediate target-only audit. Both the generic x64 closure and
the selected main Frontend import closure retain their prior full audits.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from verify_checker_entry import CATEGORIES, STANDARD_ROOTS, audit, digest, write_json

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = Path(__file__).resolve().parent
TARGET = 'AguaLFrontSourceIds'


def prepare(args):
    out = args.output.resolve()
    out.mkdir()
    generic = json.loads(args.generic_checkpoint.read_text())
    main = json.loads(args.main_checkpoint.read_text())
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit']:
        raise ValueError('generic closure has not passed its recursive audit')
    generic_base = Path(generic['canonical_object_root'])
    main_base = Path(main['retained_build'])
    generic_log, main_log = ROOT / generic['kernel_log'], ROOT / main['kernel_log']
    if digest(main_log) != main['kernel_log_sha256']:
        raise ValueError('main kernel audit log changed')
    for log in [generic_log, main_log]:
        if not all(re.search(re.escape(c) + r'\s*<none>', log.read_text()) for c in CATEGORIES):
            raise ValueError('nonempty prior audit assumption category')
    selected = {}

    def visit(name):
        if name in selected:
            return
        expected = main['objects'][name]
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            if digest(main_base / (name + suffix)) != expected[key]:
                raise ValueError(f'main canonical bytes changed: {name}{suffix}')
        if digest(ROOT / 'rocq' / (name + '.v')) != expected['source_sha256']:
            raise ValueError(f'main source changed: {name}')
        selected[name] = expected
        output = subprocess.check_output(['coqdep', '-R', str(main_base), 'ConLeche',
                                          str(main_base / (name + '.v'))], text=True)
        for dependency in re.findall(re.escape(str(main_base)) + r'/([^\s:]+)\.vo', output.split(': ', 1)[1]):
            visit(dependency)

    visit('Frontend')
    if len(selected) != 9:
        raise ValueError('expected exact nine-module Frontend import closure')
    dependencies, bases = {}, []
    for label, base, expected, checkpoint, log in [
            ('generic' + str(generic['module_count']), generic_base, generic['objects'], args.generic_checkpoint, generic_log),
            ('main2113-frontend9', main_base, selected, args.main_checkpoint, main_log)]:
        bases.append({'label': label, 'canonical_directory': str(base), 'module_count': len(expected),
                      'checkpoint': str(checkpoint.relative_to(ROOT)), 'checkpoint_sha256': digest(checkpoint),
                      'kernel_log': str(log.relative_to(ROOT)), 'kernel_log_sha256': digest(log)})
        for name, hashes in expected.items():
            current = {key: digest(base / (name + suffix)) for suffix, key in
                       [('.v', 'source_sha256'), ('.vo', 'object_sha256')]}
            if any(current[k] != hashes[k] for k in current):
                raise ValueError(f'canonical base changed: {label}/{name}')
            if name in dependencies:
                if any(dependencies[name][k] != v for k, v in current.items()):
                    raise ValueError(f'import identities disagree: {name}')
                dependencies[name]['audited_in'].append(label)
            else:
                dependencies[name] = dict(current, audited_in=[label])
                for suffix in ['.v', '.vo']:
                    shutil.copy2(base / (name + suffix), out / (name + suffix))
    if len(dependencies) != generic['module_count'] + 9:
        raise ValueError('unexpected source-ID dependency inventory')
    source = ROOT / 'rocq' / (TARGET + '.v')
    if digest(source) != digest(args.new_objects / source.name):
        raise ValueError('compiled target source differs from live source')
    targets = {TARGET: {'source_sha256': digest(source), 'object_sha256': digest(args.new_objects / (TARGET + '.vo'))}}
    for suffix in ['.v', '.vo']:
        shutil.copy2(args.new_objects / (TARGET + suffix), out / (TARGET + suffix))
    previous_path = SCRIPTS / 'checker-front-insert-checkpoint.json'
    previous = json.loads(previous_path.read_text())
    library = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    libraries = {str(p): digest(p) for p in sorted(library.rglob('*.vo'))}
    if libraries != previous['installed_library_inventory']:
        raise ValueError('installed library identities changed')
    inputs = [Path(__file__), SCRIPTS / 'verify_checker_entry.py', args.generic_checkpoint, args.main_checkpoint,
              generic_log, main_log, previous_path, source, *(ROOT / 'rocq' / (n + '.v') for n in selected)]
    files = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Actual parser ID-table get, put and fresh operations are linked to the existing Frontend.table_get, cons update and table_bound at exact natural IDs. Word-to-natural conversion is injective; natural-to-word queries require the precise 64-bit range bound. New sparse insertion still carries its real no-growth condition. This links source handle-table operations; semantic arena handle decoding, growth, whole parser and acceptance remain open.',
        'audit_kind': 'target-only with audited dependency reuse', 'canonical_object_root': str(out),
        'recursively_rechecked_standard_roots': STANDARD_ROOTS, 'dependency_count': len(dependencies),
        'target_modules': [TARGET], 'dependencies': dependencies, 'targets': targets,
        'bases': bases, 'files': files, 'selected_main_modules': list(selected),
        'installed_library_inventory': libraries, 'audit_pending': True,
        'rocq_version': subprocess.check_output(['coqc', '--version'], text=True).strip()}
    write_json(out / 'checkpoint.json', manifest)
    write_json(out / 'modules.json', list(dependencies) + [TARGET])
    print(f'Frozen {len(dependencies)} audited dependencies and source-ID target.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generic-checkpoint', type=Path, default=SCRIPTS / 'front-nat-checkpoint.json')
    parser.add_argument('--main-checkpoint', type=Path, default=ROOT / 'verification/logs/rocq-actual-rhs-computation-and-bare-typing-checkpoint.json')
    parser.add_argument('--new-objects', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--rss-limit-kib', type=int, default=1258291)
    parser.add_argument('--available-floor-kib', type=int, default=2097152)
    args = parser.parse_args()
    prepare(args)
    audit(args)


if __name__ == '__main__':
    main()
