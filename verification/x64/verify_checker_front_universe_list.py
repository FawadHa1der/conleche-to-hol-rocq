#!/usr/bin/env python3
"""Target-check complete actual universe-list storage, derived metadata scan and interning.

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
SOURCE_TARGETS = ['AguaLArenaUniverseListFindCode', 'AguaLArenaUniverseListGraph', 'AguaLArenaUniverseListInternCode', 'AguaLArenaUniverseListMatchCode', 'AguaLArenaUniverseListPushRoom', 'AguaLArenaUniverseListReadCode', 'AguaLArenaUniverseListReadModel', 'AguaLArenaUniverseListInternControl', 'AguaLArenaUniverseListMatch', 'AguaLArenaUniverseListPhysical', 'AguaLArenaUniverseListPushCode', 'AguaLArenaUniverseListReadStep', 'AguaLArenaUniverseListFindCall', 'AguaLArenaUniverseListGrowthFrame', 'AguaLArenaUniverseListPushHead', 'AguaLArenaUniverseListPushSlot', 'AguaLArenaUniverseListReadLoop', 'AguaLArenaUniverseListReadback', 'AguaLArenaUniverseListRecord', 'AguaLArenaUniverseListColumnTail', 'AguaLArenaUniverseListFindStep', 'AguaLArenaUniverseListPushInsert', 'AguaLArenaUniverseListRelation', 'AguaLArenaUniverseListSyntax', 'AguaLArenaUniverseListAppend', 'AguaLArenaUniverseListColumnStore', 'AguaLArenaUniverseListFindModel', 'AguaLArenaUniverseListFindReturns', 'AguaLArenaUniverseListPushMemory', 'AguaLArenaUniverseListFindLoop', 'AguaLArenaUniverseListFindReady', 'AguaLArenaUniverseListInternOutcome', 'AguaLArenaUniverseListPushPrefix', 'AguaLArenaUniverseListPushTail', 'AguaLArenaUniverseListFindFunction', 'AguaLArenaUniverseListInternModel', 'AguaLArenaUniverseListPushBody', 'AguaLArenaUniverseListFindInvoke', 'AguaLArenaUniverseListPushInvoke', 'AguaLArenaUniverseListFindLogical', 'AguaLArenaUniverseListInternPush', 'AguaLArenaUniverseListInternFind', 'AguaLArenaUniverseListInternScratch', 'AguaLArenaUniverseListInternTail', 'AguaLArenaUniverseListInternComplete', 'AguaLArenaUniverseListInternInvoke']
TARGETS = SOURCE_TARGETS + ['AguaCheckerFrontUniverseListMatch', 'AguaCheckerFrontUniverseListFind', 'AguaCheckerFrontUniverseListPush', 'AguaCheckerFrontUniverseListIntern']
GENERATORS = ['front_universe_list_match_checker.py', 'front_universe_list_find_checker.py', 'front_universe_list_push_checker.py', 'front_universe_list_intern_checker.py']


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-front-run-basic-loop-checkpoint.json'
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
        ('expression3250', args.expression_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-front-run-basic-loop-target-kernel.log'),

    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'expression3250' and digest(log) != entry['audit']['kernel_log_sha256']:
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
    if len(dependencies) != generic['module_count'] + 1069:
        raise ValueError('expected generic modules plus 1069 audited concrete/scanner/source modules')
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
    for path in [generic_path, entry_path, Path(__file__), *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    for name in TARGETS:
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S):
            for dependency in block.split():
                if dependency not in dependencies and dependency not in TARGETS:
                    raise ValueError('target has an unfrozen dependency: ' + name + '/' + dependency)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Original ls_match and ls_find refine full physical word-list equality and collision-safe logical table lookup. Original ls_push executes its actual inline levelHasParam scan; the derived metadata is the defined bitwise OR fold over physical pool words, then complete checked three-word append, column58 write, both storage tiers and original fingerprint growth preserve full stores and columns. Original intern_ls derives its real lit_hash, matcher/finder and push calls and refines an independent persistent-first two-tier logical interning operation with exact caller restoration. Physical universe-list readback and concrete name/level-based syntax interpretation are proved. No child invocation oracle, hash-injectivity assumption, axiom or admission is used. The results are partial correctness of successful source-IR execution from explicit full store and capacity invariants. Actual ls_put source-ID hydration, ls_node validation, complete initializer/graph/constant integration, all mixed frontend constructors, allocator/native termination and full artifact acceptance remain open.',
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
