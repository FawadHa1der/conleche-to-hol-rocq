#!/usr/bin/env python3
"""Target-check complete declaration-arena retention through actual mixed source allocation.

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
SOURCE_TARGETS = ['AguaLArenaUniverseListObservedEquivalent', 'AguaLFrontDeclMixedMeaning', 'AguaLFrontDeclMixedRow', 'AguaLFrontDeclMixedArena']
TARGETS = ['AguaLArenaUniverseListObservedEquivalent', 'AguaLFrontDeclMixedMeaning', 'AguaLFrontDeclMixedRow', 'AguaLFrontDeclMixedArena', 'AguaCheckerFrontDeclarationArrayFrame', 'AguaCheckerFrontSevenViews', 'AguaCheckerFrontEightViews', 'AguaCheckerFrontLiteralViews', 'AguaCheckerFrontTenViews', 'AguaCheckerFrontMixedNameViews', 'AguaCheckerFrontMixedLevelViews', 'AguaCheckerFrontApplyTenHistory', 'AguaCheckerFrontApplyMixedNameHistory', 'AguaCheckerFrontApplyMixedLevelHistory', 'AguaCheckerFrontWholeMixedNameHistory', 'AguaCheckerFrontWholeMixedLevelHistory', 'AguaCheckerFrontWholeTenHistory', 'AguaCheckerFrontWholeMixedArena', 'AguaCheckerFrontWholeMixedRichArena']
GENERATORS = ['front_declaration_array_frame_checker.py', 'front_seven_views_checker.py', 'front_eight_views_checker.py', 'front_literal_views_checker.py', 'front_ten_views_checker.py', 'front_mixed_views_checker.py', 'front_apply_ten_history_checker.py', 'front_apply_mixed_history_checker.py', 'front_whole_mixed_history_checker.py', 'front_whole_mixed_arena_checker.py', 'front_whole_mixed_rich_arena_checker.py']


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-front-declaration-history-checkpoint.json'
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
        ('expression3856', args.expression_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-front-declaration-history-target-kernel.log'),

    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'expression3856' and digest(log) != entry['audit']['kernel_log_sha256']:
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
    if len(dependencies) != generic['module_count'] + 1675:
        raise ValueError('expected generic modules plus 1675 audited concrete/scanner/source modules')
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
    files = dict(entry['files'])
    for relative, old_hash in files.items():
        if digest(ROOT / relative) != old_hash:
            raise ValueError(f'prior concrete generator input changed: {relative}')
    for path in [generic_path, entry_path, Path(__file__), ROOT / 'verification/logs/x64-front-declaration-mixed-arena-build.log', ROOT / 'verification/logs/checker-front-declaration-mixed-arena-build.log', *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    for name in TARGETS:
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S):
            for dependency in block.split():
                if dependency not in dependencies and dependency not in TARGETS:
                    raise ValueError('target has an unfrozen dependency: ' + name + '/' + dependency)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Complete prior DeclarationArena meanings survive simultaneous name, universe, universe-list and expression graph extension, including every nested physical type/value leaf and bounded parameter slice. Original source footprint checking covers 161 transitive callees and proves that front_init, apply_rec, apply_expr and line_rec preserve both declaration storage arrays. Actual seven-case, constant and literal construction recover old graph-view extension, using equality of logical graphs represented by the same physical memory instead of assuming hidden graph identities. Exact name/universe source applications retain their proved extensions. All ten actual expression source applications and all mixed name/universe/header whole front_line calls preserve ParamReady and the complete earlier DeclarationArena. The final mixed whole-line endpoint also yields the exact rich ExportC update and full Utf8State, with source parsing discharging literal UTF-8 validity. No supplied decoder, graph extension, child-call result or array footprint is used at the integrated endpoint. Successful original interpreter calls, initialized source/parameter/declaration invariants, accepted source records, input word bounds and the finite validation budget remain explicit. Arbitrary interleaved file folding with ordinary declarations, inductive hydration, checker integration, compiler/runtime refinement and native artifact acceptance remain open. A final release still requires full recursive closure checking.',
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
