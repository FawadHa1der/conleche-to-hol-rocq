#!/usr/bin/env python3
"""Target-check complete original rule installation and permanent vector geometry.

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
SOURCE_TARGETS = ['AguaLFrontInductiveRuleInstallCode', 'AguaLFrontRichRule', 'AguaLFrontInductiveRuleInstallCalls', 'AguaLFrontInductiveRuleInstallStores', 'AguaLFrontInductivePermanentRule', 'AguaLFrontInductivePermanentRuleFrame', 'AguaLFrontInductivePermanentRuleVector', 'AguaLFrontInductiveRulesGeometry', 'AguaLFrontInductivePermanentRuleLifetime']
TARGETS = SOURCE_TARGETS + ['AguaCheckerFrontInductiveGetterMeaning', 'AguaCheckerFrontInductiveRuleInstall']
GENERATORS = ['front_inductive_getter_meaning_checker.py', 'front_inductive_rule_install_checker.py']
CORRECTION = ROOT / 'verification/logs/x64-rec-required-mask-scope-correction.json'


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-front-inductive-permanent-type-checkpoint.json'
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
        ('expression4196', args.expression_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-front-inductive-permanent-type-target-kernel.log'),

    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'expression4196' and digest(log) != entry['audit']['kernel_log_sha256']:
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
    if len(dependencies) != generic['module_count'] + 2015:
        raise ValueError('expected generic modules plus 2015 audited concrete/scanner/source modules')
    reproduced = out / 'reproduced'
    for script in GENERATORS:
        subprocess.run(['python3', str(SCRIPTS / script), str(reproduced)], check=True)
    for name in SOURCE_TARGETS:
        shutil.copy2(ROOT / 'rocq' / (name + '.v'), reproduced / (name + '.v'))
    targets = {}
    build_logs = '\n'.join((ROOT / name).read_text() for name in [
        'verification/logs/x64-front-inductive-permanent-rule-build.log',
        'verification/logs/checker-front-inductive-permanent-rule-build.log'])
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
    for path in [generic_path, entry_path, Path(__file__), CORRECTION, ROOT / 'verification/logs/x64-front-inductive-permanent-rule-build.log', ROOT / 'verification/logs/checker-front-inductive-permanent-rule-build.log', *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    for name in TARGETS:
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S):
            for dependency in block.split():
                if dependency not in dependencies and dependency not in TARGETS:
                    raise ValueError('target has an unfrozen dependency: ' + name + '/' + dependency)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. The original pinned parse_rule_d invocation now constructs a complete permanent eleven-word source rule. Both actual raw-ID loads and original name_get/expr_get invocations are extracted; successful getters derive unchanged states, concrete handles, source table lookups and physical name/expression meanings. All eleven checked stores retain the exact source field count, constructor identity, plain firing mode, zero constructor parameters, false K/eta flags, and arbitrary nested RHS decoded through the explicit UTF-8 rule bridge. The endpoint proves rich ExportC.ruleOf success, final permanent rule meaning, owned-record/header/neighbor preservation, caller locals and full frontend source state. Entry premises are an allocated eleven-word destination, complete source/UTF-8 state and the typed raw RuleStored relation previously supplied by hydration; the enclosing rule allocator and hydrated vector composition must discharge destination and raw-record premises. Generic ordered permanent rule vectors, complete meaning transport, earlier-prefix lifetime, and exact multiplication/subrecord geometry under the original 32-bit count guard are checked. Actual ind_rules_go recursion, ind_rules allocation/return pointer-count composition, enclosing ind_rec including parser-derived argument-position bounds, validation/install loops, whole-file checker/native-artifact refinement and final independent recursive audit remain open; full_port_complete remains false.',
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
