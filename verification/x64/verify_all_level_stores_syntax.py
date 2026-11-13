#!/usr/bin/env python3
"""Recursively audit complete all name interning at the exact Syntax types."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
from verify_level_syntax import ROOT, CATEGORIES, digest, save, run

TARGETS = ['AguaLArenaZeroStoresSyntax', 'AguaLArenaSuccStoresSyntax', 'AguaLArenaBinaryStoresSyntax']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--generic-checkpoint', type=Path,
                        default=ROOT / 'verification/x64/all-level-stores-checkpoint.json')
    parser.add_argument('--syntax-checkpoint', type=Path,
                        default=ROOT / 'verification/x64/param-stores-syntax-checkpoint.json')
    args = parser.parse_args()
    generic, prior = (json.loads(p.read_text()) for p in [args.generic_checkpoint, args.syntax_checkpoint])
    if generic['kernel_audit_pending'] or generic['kernel_audit']['exit'] or prior['audit']['exit_code']:
        raise ValueError('both source snapshots must have passed recursive audits')
    prior_log = ROOT / 'verification/logs/x64-param-stores-syntax-kernel.log'
    generic_log = ROOT / generic['kernel_log']
    if digest(prior_log) != prior['kernel_log_sha256']:
        raise ValueError('prior target kernel log identity changed')
    for log in [prior_log, generic_log]:
        if not all(re.search(re.escape(c) + r'\s*<none>', log.read_text()) for c in CATEGORIES):
            raise ValueError('nonempty source audit assumption category')
    out = args.output.resolve()
    out.mkdir()
    objects = {}
    for label, base, expected in [
        ('generic1619', Path(generic['canonical_object_root']), generic['objects']),
        ('syntax1614', Path(prior['canonical_object_root']), {**prior['dependencies'], **prior['targets']})
    ]:
        for name, hashes in expected.items():
            current = {key: digest(base / (name + suffix)) for suffix, key in
                       [('.v', 'source_sha256'), ('.vo', 'object_sha256')]}
            if any(current[key] != hashes[key] for key in current):
                raise ValueError(f'canonical base bytes changed: {label}/{name}')
            if name in objects:
                if any(objects[name][key] != current[key] for key in current):
                    raise ValueError(f'base dependency identities disagree: {name}')
                objects[name]['audited_in'].append(label)
            else:
                objects[name] = dict(current, audited_in=[label])
                for suffix in ['.v', '.vo']:
                    shutil.copy2(base / (name + suffix), out / (name + suffix))
    if len(objects) != generic['module_count'] + 20:
        raise ValueError('expected generic closure plus SetTheory/Syntax/eighteen prior specializations')
    files = dict(prior['files'])
    for relative, expected in files.items():
        if digest(ROOT / relative) != expected:
            raise ValueError(f'prior source input changed: {relative}')
    target_sources = [ROOT / 'rocq' / (n + '.v') for n in TARGETS]
    for path in [Path(__file__), *target_sources, args.generic_checkpoint, args.syntax_checkpoint, generic_log, prior_log]:
        files[str(path.relative_to(ROOT))] = digest(path)
    compiled = []
    for source in target_sources:
        shutil.copy2(source, out / source.name)
        compiled.append(run(['coqc', '-time', '-R', str(out), 'ConLeche', str(out / source.name)], out / (source.stem + '-compile.log')))
    (out / 'compile.log').write_text(''.join((out / (n + '-compile.log')).read_text() for n in TARGETS))
    checked = run(['coqchk', '-silent', '-o', '-R', str(out), 'ConLeche', *('ConLeche.' + n for n in TARGETS)], out / 'kernel.log')
    if not all(re.search(re.escape(c) + r'\s*<none>', (out / 'kernel.log').read_text()) for c in CATEGORIES):
        raise ValueError('nonempty target audit assumption category')
    for relative, expected in files.items():
        if digest(ROOT / relative) != expected:
            raise ValueError(f'live input changed during audit: {relative}')
    for name, expected in objects.items():
        if any(digest(out / (name + suffix)) != expected[key] for suffix, key in
               [('.v', 'source_sha256'), ('.vo', 'object_sha256')]):
            raise ValueError(f'frozen dependency changed during audit: {name}')
    library = Path(subprocess.check_output(['coqc', '-where'], text=True).strip())
    libraries = {str(p): digest(p) for p in sorted(library.rglob('*.vo'))}
    if libraries != prior['installed_library_inventory']:
        raise ValueError('installed library inventory changed')
    targets = {n: {'source_sha256': digest(out / (n + '.v')), 'object_sha256': digest(out / (n + '.vo'))} for n in TARGETS}
    manifest = {'scope': 'Complete actual zero, successor, max and imax interning returns exact Syntax constructors through the final physical heap name decoder, retaining every level and name store, constructed graph, prior views and caller locals. Metadata is computed exactly. Together with the prior parameter theorem all five level forms have the shared invariant. Incoming stores and finite child readings remain explicit; shared initialization, remaining arena/parser and staged acceptance remain open.',
                'audit_kind': 'full recursive target import closure', 'canonical_object_root': str(out),
                'dependency_snapshot_count': len(objects), 'files': files, 'dependencies': objects,
                'targets': targets, 'compile': compiled, 'audit': checked,
                'kernel_log_sha256': digest(out / 'kernel.log'), 'all_four_assumption_categories_empty': True,
                'installed_library_inventory': libraries}
    save(out / 'checkpoint.json', manifest)
    save(out / 'modules.json', list(objects) + TARGETS)
    save(ROOT / 'verification/x64/all-level-stores-syntax-checkpoint.json', manifest)
    for kind in ['compile', 'kernel']:
        name = 'build' if kind == 'compile' else 'kernel'
        shutil.copy2(out / (kind + '.log'), ROOT / f'verification/logs/x64-all-level-stores-syntax-{name}.log')
    print('PASS constructed exact Syntax; full recursive target closure:', checked, flush=True)


if __name__ == '__main__':
    main()
