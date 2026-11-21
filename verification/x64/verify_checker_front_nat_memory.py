#!/usr/bin/env python3
"""Target-check actual natural-literal allocation from source digits to the complete physical limb reader.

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
SOURCE_TARGETS = ['AguaLFrontNatPoolWrite', 'AguaLFrontNatMadSlice', 'AguaLFrontNatMadPhysical', 'AguaLFrontNatPoolSlice', 'AguaLFrontNatMadValue', 'AguaLFrontNatDecCode', 'AguaLFrontNatDecModel', 'AguaLFrontNatDecWrites', 'AguaLFrontNatDecCalculate', 'AguaLFrontNatDecLoop', 'AguaLFrontNatDecInvoke', 'AguaLFrontNatDecFrame', 'AguaLFrontNatDecRoom', 'AguaLFrontNatLimbAppend', 'AguaLFrontNatDecAppendValue', 'AguaLFrontNatDecChunkValue', 'AguaLFrontNatDecChunkSize', 'AguaLFrontNatDecStepValue', 'AguaLFrontNatDecLoopValue', 'AguaLFrontNatDecValue', 'AguaLFrontNatLiteralSpanValue', 'AguaLFrontNatDecSource']
TARGETS = ['AguaLFrontNatPoolWrite', 'AguaLFrontNatMadSlice', 'AguaLFrontNatMadPhysical', 'AguaLFrontNatPoolSlice', 'AguaLFrontNatMadValue', 'AguaLFrontNatDecCode', 'AguaLFrontNatDecModel', 'AguaLFrontNatDecWrites', 'AguaLFrontNatDecCalculate', 'AguaLFrontNatDecLoop', 'AguaLFrontNatDecInvoke', 'AguaLFrontNatDecFrame', 'AguaLFrontNatDecRoom', 'AguaLFrontNatLimbAppend', 'AguaLFrontNatDecAppendValue', 'AguaLFrontNatDecChunkValue', 'AguaLFrontNatDecChunkSize', 'AguaLFrontNatDecStepValue', 'AguaLFrontNatDecLoopValue', 'AguaLFrontNatDecValue', 'AguaLFrontNatLiteralSpanValue', 'AguaLFrontNatDecSource', 'AguaCheckerFrontNatMemory', 'AguaCheckerFrontNatDec']
GENERATORS = ['front_nat_memory_checker.py', 'front_nat_dec_checker.py']


def prepare(args):
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('output must be a new empty directory')
    generic_path = args.generic_checkpoint.resolve()
    entry_path = SCRIPTS / 'checker-front-nat-arithmetic-checkpoint.json'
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
        ('expression3533', args.expression_base, {**entry['dependencies'], **entry['targets']}, entry_path,
         ROOT / 'verification/logs/checker-front-nat-arithmetic-target-kernel.log'),

    ]:
        directory = directory.resolve()
        names = json.loads((directory / 'modules.json').read_text())
        if len(set(names)) != len(names) or set(names) != set(expected):
            raise ValueError(f'wrong {label} module inventory')
        log_text = log.read_text()
        if not all(re.search(re.escape(c) + r'\s*<none>', log_text) for c in CATEGORIES):
            raise ValueError(f'nonempty assumption category in {label}')
        if label == 'expression3533' and digest(log) != entry['audit']['kernel_log_sha256']:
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
    if len(dependencies) != generic['module_count'] + 1352:
        raise ValueError('expected generic modules plus 1352 audited concrete/scanner/source modules')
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
    for path in [generic_path, entry_path, Path(__file__), ROOT / 'verification/logs/x64-front-nat-memory-build.log', ROOT / 'verification/logs/checker-front-nat-memory-build.log', *(SCRIPTS / n for n in GENERATORS), *(ROOT / 'rocq' / (n + '.v') for n in SOURCE_TARGETS)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    for name in TARGETS:
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (out / (name + '.v')).read_text(), re.S):
            for dependency in block.split():
                if dependency not in dependencies and dependency not in TARGETS:
                    raise ValueError('target has an unfrozen dependency: ' + name + '/' + dependency)
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. The actual pinned nat_mad complete checked physical pool loop realizes arbitrary-length multiword multiply/add and its final carry. The exact original nat_dec body is kernel-certified, including actual dec_chunk and nat_mad child calls, initial capacity guard, every carry append, final CTL[0] publication and returned slice. Successful original nat_dec on an original scanner-validated quoted natural, under initial PoolOK and input byte length below 2^64, stores exactly that unbounded source natural under the complete physical exprLimbValue/exprPoolWords reader; arbitrary decimal lengths and leading zeroes are included, with no supplied decoder, child-call witness or scalar sentinel exclusion. Nonwrapping limb bounds are derived from source capacity guards; all input bytes, unrelated arena records/control words and capacities are preserved. Shared literal interning, preservation of previously allocated pool objects, full literal expression frontend, remaining source categories and native compiler/runtime/artifact acceptance remain open.',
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
