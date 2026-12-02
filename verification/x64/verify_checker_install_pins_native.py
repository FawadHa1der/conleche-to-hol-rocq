#!/usr/bin/env python3
"""Freeze and audit the physical reserved-pin and preparation/installation name correspondence.

Only --audit launches a checker. The prepared candidate remains immutable;
successful and failed attempts receive separate logs and receipts.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
OBJECTS = NATIVE / 'x64-install-pins5377'
WORK = NATIVE / 'x64-ground-loop-work'
LINUX_MIRROR = '/tmp/conagua-install-pins5377'
PRIOR = SCRIPTS / 'checker-install-trace-checkpoint.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-pins-native-audit-proposal.json'
SOURCES = ['AguaLPinInCode', 'AguaLPinInMeaning', 'AguaLRomNamesRange', 'AguaLInstallNameMask', 'AguaLRomNamesReadFrame', 'AguaLInstallRowName']
TARGETS = ['AguaLPinInCode', 'AguaLPinInMeaning', 'AguaLRomNamesRange', 'AguaCheckerPinInMeaning', 'AguaLInstallNameMask', 'AguaCheckerInstallEntryArrayFrame', 'AguaCheckerPrepareReservedFrame', 'AguaLRomNamesReadFrame', 'AguaCheckerPrepareCompletePins', 'AguaCheckerInstallStepPrefixFrame', 'AguaLInstallRowName', 'AguaCheckerEntryPreparedPins', 'AguaCheckerEntryPreparedAcceptedPins']
GENERATORS = ['pin_in_meaning_checker.py', 'install_entry_array_frame_checker.py', 'prepare_reserved_frame_checker.py', 'prepare_complete_pins_checker.py', 'install_step_prefix_frame_checker.py', 'entry_prepared_pins_checker.py', 'entry_prepared_accepted_pins_checker.py']
IMPORTS = ROOT / 'verification/logs/x64-install-pins-main3070-import-proposal.json'
IMPORT_OBJECTS = NATIVE / 'x64-install-pins-main3070-imports'
BUILD_LOG = ROOT / 'verification/logs/x64-install-pins-native-build.log'
ATTEMPTS = ROOT / 'verification/logs/x64-install-pins-native-firstcheck-attempts.json'
CATEGORIES = ['Axioms:', 'Constants/Inductives relying on type-in-type:',
              'Constants/Inductives relying on unsafe (co)fixpoints:',
              'Inductives whose positivity is assumed:']
GUARDS = {'rss_limit_kib': 1258291, 'host_actually_free_kib_floor': 2097152,
          'host_memory_free_percentage_floor': 20, 'sampling_seconds': 0.2,
          'additional_time_limit_seconds': 600}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + '\n')


def memory():
    vm = subprocess.check_output(['/usr/bin/vm_stat'], text=True)
    page_size = int(re.search(r'page size of (\d+) bytes', vm).group(1))
    pages = int(re.search(r'^Pages free:\s*(\d+)\.', vm, re.M).group(1))
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
    percentage = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
    return {'host_free_pages': pages, 'host_page_size_bytes': page_size,
            'host_actually_free_kib': pages * page_size // 1024,
            'host_memory_free_percentage': percentage}


def runtime(libraries):
    provenance = json.loads(PROVENANCE.read_text())
    assert (provenance['rocq_runtime'], provenance['rocq_core'], provenance['ocaml']) == ('9.2.0', '9.2.0', '5.4.1')
    assert len(provenance['native_artifact_sha256']) == 3705
    for path, expected in provenance['native_artifact_sha256'].items():
        assert digest(Path(path)) == expected, path
    prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(libraries) == 703
    actual = {}
    for path, expected in libraries.items():
        assert path.startswith(prefix)
        copied = NATIVE / 'linux-coqlib' / path[len(prefix):]
        assert digest(copied) == expected, path
        actual[str(copied)] = expected
    assert {str(p) for p in (NATIVE / 'linux-coqlib').rglob('*.vo')} == set(actual)
    return provenance


def check_pairs(directory, pairs):
    for name, pair in pairs.items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert digest(directory / (name + suffix)) == pair[key], (name, suffix)


def check_files(files):
    for path, expected in files.items():
        assert digest(ROOT / path) == expected, path


def imported_pairs(previous_pairs):
    assert digest(IMPORTS) == '2246b39073ff90732595905ac361c43d5da15381c940d722d8180a666f358653'
    imported = json.loads(IMPORTS.read_text())
    checkpoint = ROOT / imported['import_checkpoint']
    assert digest(checkpoint) == imported['import_checkpoint_sha256']
    audited = json.loads(checkpoint.read_text())
    assert audited['module_count'] == 3070 and audited['assumption_categories'] == 'all four empty'
    assert digest(ROOT / audited['kernel_log']) == audited['kernel_log_sha256'] == imported['recursive_kernel_log_sha256']
    assert all(re.search(re.escape(label) + r'\s*<none>', (ROOT / audited['kernel_log']).read_text()) for label in CATEGORIES)
    pairs = imported['new_imported_modules']
    assert len(pairs) == imported['imported_module_count'] == 61
    assert not (set(pairs) & set(previous_pairs))
    assert len(imported['existing_prior_overlap']) == 15
    for name, pair in imported['existing_prior_overlap'].items():
        for key in ['source_sha256', 'object_sha256']:
            assert pair[key] == previous_pairs[name][key] == audited['objects'][name][key]
    for name, pair in pairs.items():
        assert pair == audited['objects'][name]
        assert digest(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
    check_pairs(IMPORT_OBJECTS, pairs)
    closure = imported['dependency_closure']
    assert set(closure) == set(pairs) | set(imported['existing_prior_overlap'])
    assert all(set(deps) <= set(closure) for deps in closure.values())
    return imported, pairs, audited


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists(), 'preserve an existing candidate/proposal'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty'] and prior['audit']['resource_stop'] is None
    previous_pairs = {**prior['dependencies'], **prior['targets']}
    assert len(previous_pairs) == 5303
    previous_root = Path(prior['native_checked_object_root'])
    check_pairs(previous_root, previous_pairs)
    check_pairs(WORK, previous_pairs)
    imported, new_imports, main = imported_pairs(previous_pairs)
    dependencies = {**previous_pairs, **new_imports}
    assert len(dependencies) == 5364
    files = {**prior['files'], **prior['supplemental_files']}
    check_files(files)
    provenance = runtime(prior['installed_library_inventory'])
    old_log = ROOT / 'verification/logs/checker-install-trace-target-kernel.log'
    assert digest(old_log) == prior['audit']['kernel_log_sha256']
    assert all(re.search(re.escape(label) + r'\s*<none>', old_log.read_text()) for label in CATEGORIES)
    attempts = json.loads(ATTEMPTS.read_text())
    assert len(attempts['attempts']) == 18 and attempts['failed_attempts'] == 5 and attempts['successful_targets'] == 13
    assert attempts['guard_stopped_attempts'] == 0
    original = json.loads((ROOT / 'verification/logs/x64-install-pins-native-firstcheck-proposal.json').read_text())
    assert original['prior_checkpoint_sha256'] == digest(PRIOR)
    assert set(attempts['proposed_sources']) == set(TARGETS)
    for name, source in attempts['proposed_sources'].items():
        assert hashlib.sha256(source['source_text'].encode()).hexdigest() == source['source_sha256'] == original['source_hashes'][name]
    observations_path = ROOT / attempts['prelaunch_observations']
    assert digest(observations_path) == attempts['prelaunch_observations_sha256']
    observations = json.loads(observations_path.read_text())['observations']
    assert len(observations) == 19
    for observation in observations:
        assert hashlib.sha256(observation['raw_text'].encode()).hexdigest() == observation['sha256']
        assert json.loads(observation['raw_text']) == observation['value']
        assert observation['value']['helper_sha256'] == digest(SCRIPTS / 'compile_install_pins_native.py')
    admitted = [o for o in observations if o['value']['captured_free_meets_floor'] and o['value']['captured_percentage_meets_floor']]
    assert len(admitted) == 18
    targets = {}
    for attempt in attempts['attempts']:
        assert hashlib.sha256(attempt['source_text'].encode()).hexdigest() == attempt['source_sha256']
        assert hashlib.sha256(attempt['log_text'].encode()).hexdigest() == attempt['log_sha256']
        assert hashlib.sha256(attempt['receipt_raw_text'].encode()).hexdigest() == attempt['receipt_sha256']
        raw_receipt = json.loads(attempt['receipt_raw_text'])
        assert all(attempt[k] == v for k, v in raw_receipt.items())
        assert attempt['log_text'] in BUILD_LOG.read_text()
        assert attempt['monitor_error'] is None and attempt['resource_stop'] is None
        assert attempt['guards'] == {'seconds':45, 'rss_kib':1258291, 'host_actually_free_kib':2097152, 'host_memory_free_percentage':20, 'sampling_seconds':0.05}
        assert attempt['exit_code'] in [0, 1]
        matching = [o for o in admitted if o['sha256'] == attempt['prelaunch_observation_sha256']]
        assert len(matching) == 1 and matching[0]['value']['source_sha256'] == attempt['source_sha256'] and matching[0]['value']['module'] == attempt['module']
        assert attempts['driver_helpers'][attempt['driver_helper']] == attempt['driver_helper_sha256']
        if attempt['exit_code'] == 0:
            assert attempt['module'] not in targets
            targets[attempt['module']] = {k: attempt[k] for k in ['source_sha256', 'object_sha256']}
    assert list(targets) == TARGETS
    assert len({a['prelaunch_observation_sha256'] for a in attempts['attempts']}) == len(admitted)
    for name, pair in targets.items():
        recorded = attempts['successful_receipt_mapping'][name]
        for key in ['source_sha256', 'object_sha256']:
            assert recorded[key] == pair[key]
    check_pairs(WORK, targets)
    assert len(attempts['no_compiler_stops']) == 1
    stop = attempts['no_compiler_stops'][0]
    assert digest(ROOT / stop['path']) == stop['sha256'] == hashlib.sha256(stop['raw_text'].encode()).hexdigest()
    assert json.loads(stop['raw_text']) == stop['value']
    assert stop['value']['compiler_launched'] is False and stop['value']['helper_exit_code'] == 1
    for generator in list(attempts['proposed_generators'].values()) + list(attempts['intermediate_generators'].values()) + list(attempts['current_generators'].values()):
        assert hashlib.sha256(generator['source_text'].encode()).hexdigest() == generator['source_sha256']
    for name, generator in attempts['current_generators'].items():
        assert digest(SCRIPTS / name) == generator['source_sha256']
    for path, expected in {**attempts['driver_helpers'], **attempts['lineage_files']}.items():
        assert digest(ROOT / path) == expected
    OBJECTS.mkdir()
    for name, pair in dependencies.items():
        directory = previous_root if name in previous_pairs else IMPORT_OBJECTS
        for suffix in ['.v', '.vo']:
            shutil.copyfile(directory / (name + suffix), OBJECTS / (name + suffix))
    reproduced = OBJECTS / 'reproduced'
    reproduced.mkdir()
    for generator in GENERATORS:
        subprocess.run([sys.executable, str(SCRIPTS / generator), str(reproduced)], check=True)
    for name in SOURCES:
        shutil.copyfile(ROOT / 'rocq' / (name + '.v'), reproduced / (name + '.v'))
    for name in TARGETS:
        assert digest(reproduced / (name + '.v')) == targets[name]['source_sha256']
        assert f"COMPILED {name} SOURCE {targets[name]['source_sha256']} OBJECT {targets[name]['object_sha256']}" in BUILD_LOG.read_text().splitlines()
        for suffix in ['.v', '.vo']:
            shutil.copyfile(WORK / (name + suffix), OBJECTS / (name + suffix))
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (WORK / (name + '.v')).read_text(), re.S):
            assert set(block.split()) <= set(dependencies) | set(TARGETS), name
    additions = [PRIOR, old_log, Path(__file__), BUILD_LOG, ATTEMPTS, observations_path, IMPORTS,
        ROOT / imported['import_checkpoint'], ROOT / main['kernel_log'],
        ROOT / 'verification/logs/x64-install-pins-firstcheck-source-plan.json',
        ROOT / 'verification/logs/x64-install-pins-native-firstcheck-proposal.json',
        ROOT / 'verification/logs/x64-install-pins-firstcheck-root-metadata-review.json',
        ROOT / 'verification/logs/x64-install-pins-parser-independent-source-review-v1.json',
        ROOT / stop['path']]
    additions += [SCRIPTS / name for name in GENERATORS]
    additions += [ROOT / path for path in {**attempts['driver_helpers'], **attempts['lineage_files']}]
    additions += [ROOT / 'rocq' / (name + '.v') for name in SOURCES + list(new_imports)]
    for path in additions:
        key = str(path.relative_to(ROOT)); expected = digest(path)
        assert key not in files or files[key] == expected, key
        files[key] = expected
    manifest = {
        'scope': 'Thirteen fresh physical pin/name proofs with exact audited dependency reuse. The original pin_in recursive scan returns source-name membership for canonical represented names and preserved pin reads. Literal checker bindings establish Nat/divmod positions15..30 and reduction positions44..46. The physical 32-bit mask preserves a valid name handle; preparation and installation-prefix frame results retain reserved pin storage, scratch closure and original row-name meaning. The actual accepted check_a entry transports these properties through frontend and preparation without an AllFileInputLines premise, retaining the explicit input-size bound and successful execution premise. Six manual proof sources and seven generated binding/composition sources are distinguished. Exactly61 additional main3070 modules are imported from their already recursively audited objects, with15 exact prior overlaps and complete76-module source dependency closure; they are not fresh proofs. Eighteen firstcheck attempts, five ordinary failures, nineteen raw memory observations including one prelaunch-only stop, original sources/generators and directed repairs are retained. Full installation callee/checker semantics, enclosing physical ownership/count bounds, pending/foundation integration, actual compiler/ISA/native artifact correctness and final full recursive audit remain open. full_port_complete remains false.',
        'full_port_complete': False, 'audit_kind': 'target-only with audited dependency reuse and explicitly audited imports',
        'scope_correction': prior['scope_correction'], 'inherited_import_scope_correction': prior['inherited_import_scope_correction'],
        'canonical_object_root': LINUX_MIRROR, 'native_checked_object_root': str(OBJECTS),
        'linux_mirror_status': 'Not created by this helper; Docker is stopped. Only the native candidate is prepared.',
        'dependency_count': 5364, 'dependencies': dependencies, 'prior_audited_pair_count': 5303,
        'imported_module_count': 61, 'imported_modules': new_imports, 'import_provenance': imported,
        'targets': targets, 'target_modules': TARGETS, 'manual_target_modules': SOURCES,
        'generated_target_modules': [n for n in TARGETS if n not in SOURCES],
        'files': files, 'supplemental_files': {},
        'installed_library_inventory': prior['installed_library_inventory'],
        'compilation': {'platform': {'system': platform.system(), 'machine': platform.machine(), 'macos': platform.mac_ver()[0]},
            'compiler': str(Path(provenance['prefix']) / 'bin/coqc'), 'compiler_sha256': digest(Path(provenance['prefix']) / 'bin/coqc'),
            'environment': attempts['attempts'][-1]['environment'], 'attempt_archive': str(ATTEMPTS.relative_to(ROOT)),
            'attempt_archive_sha256': digest(ATTEMPTS), 'attempt_count': 18, 'driver_helpers': attempts['driver_helpers'],
            'successful_targets': targets, 'inherited_imports_not_recompiled': new_imports,
            'linux_mirror_scope': 'No Linux mirror or recompilation performed for this prospective cohort.'},
        'recursively_rechecked_standard_roots': prior['recursively_rechecked_standard_roots'],
        'rocq_version': prior['rocq_version'], 'audit_pending': True,
        'bases': [*prior['bases'],
            {'label': 'installation5303', 'canonical_directory': prior['canonical_object_root'],
             'checkpoint': str(PRIOR.relative_to(ROOT)), 'checkpoint_sha256': digest(PRIOR),
             'kernel_log': str(old_log.relative_to(ROOT)), 'kernel_log_sha256': digest(old_log), 'module_count': 5303},
            {'label': 'explicit_imports_main3070', 'checkpoint': imported['import_checkpoint'],
             'checkpoint_sha256': imported['import_checkpoint_sha256'], 'kernel_log': main['kernel_log'],
             'kernel_log_sha256': main['kernel_log_sha256'], 'module_count': 3070, 'new_imports': 61}]
    }
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(dependencies) + TARGETS)
    check_pairs(OBJECTS, {**dependencies, **targets})
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5377_METADATA_ONLY', len(files), 'frozen inputs;5303 prior+61 audited imports+13 fresh targets;703 libraries', flush=True)


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert len(manifest['dependencies']) == 5364 and list(manifest['targets']) == TARGETS
    prior = json.loads(PRIOR.read_text())
    previous = {**prior['dependencies'], **prior['targets']}
    imported, pairs, audited = imported_pairs(previous)
    assert manifest['dependencies'] == {**previous, **pairs}
    assert manifest['imported_modules'] == pairs and manifest['import_provenance'] == imported
    pairs = {**manifest['dependencies'], **manifest['targets']}
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5377 and set(names) == set(pairs)
    check_pairs(OBJECTS, pairs)
    check_files(manifest['files'])
    provenance = runtime(manifest['installed_library_inventory'])
    return manifest, provenance


def configuration(manifest, provenance):
    prior = json.loads(PRIOR.read_text())
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib'),
               '-R', str(OBJECTS), 'ConLeche', *manifest['recursively_rechecked_standard_roots']]
    for name in TARGETS:
        command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {'status': 'prepared for independent review; no checker launched', 'source_object_pairs': 5377,
            'prior_pairs': 5303, 'audited_imported_pairs': 61, 'dependency_pairs': 5364, 'new_targets': TARGETS, 'frozen_input_count': len(manifest['files']),
            'candidate_manifest_sha256': digest(OBJECTS / 'checkpoint.json'),
            'module_inventory_sha256': digest(OBJECTS / 'modules.json'),
            'native_object_directory': str(OBJECTS), 'linux_mirror_directory': LINUX_MIRROR,
            'native_checker': {'path': command[0], 'sha256': digest(Path(command[0]))},
            'native_environment': prior['audit_environment'], 'command': command, 'guards': GUARDS,
            'native_provenance': str(PROVENANCE.relative_to(ROOT)), 'native_provenance_sha256': digest(PROVENANCE),
            'native_runtime_artifacts_verified': 3705, 'byte_identical_linux_libraries': 703,
            'platform': {'system': platform.system(), 'machine': platform.machine(), 'macos': platform.mac_ver()[0], 'rocq': '9.2.0', 'ocaml': '5.4.1'},
            'helper_path': str(Path(__file__).relative_to(ROOT)), 'helper_sha256': digest(Path(__file__)),
            'scope': manifest['scope']}


def review():
    manifest, provenance = identities()
    proposal = json.loads(PROPOSAL.read_text())
    assert {k: v for k, v in proposal.items() if k != 'preparation_host_memory'} == configuration(manifest, provenance)
    return manifest, proposal


def audit():
    manifest, proposal = review()
    before = memory()
    assert before['host_actually_free_kib'] >= GUARDS['host_actually_free_kib_floor'] + GUARDS['rss_limit_kib']
    assert before['host_memory_free_percentage'] >= GUARDS['host_memory_free_percentage_floor']
    subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())], check=True, capture_output=True)
    number = 1
    while (OBJECTS / f'native-kernel-attempt{number:02d}.log').exists():
        number += 1
    log_path = OBJECTS / f'native-kernel-attempt{number:02d}.log'
    receipt = OBJECTS / f'native-checkpoint-attempt{number:02d}.json'
    assert not receipt.exists()
    started = time.monotonic()
    peak, minimum, min_percentage = 0, before['host_actually_free_kib'], before['host_memory_free_percentage']
    stop, error = None, None
    with log_path.open('w', buffering=1) as log:
        log.write('EXACT_COMMAND ' + json.dumps(proposal['command']) + '\nEXACT_ENVIRONMENT ' + json.dumps(proposal['native_environment'], sort_keys=True) + '\n')
        log.write('GUARDS ' + json.dumps(GUARDS, sort_keys=True) + '\n')
        process = subprocess.Popen(proposal['command'], cwd=OBJECTS, env=dict(os.environ, **proposal['native_environment']), stdout=log, stderr=log)
        try:
            while process.poll() is None:
                sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(process.pid)], text=True, capture_output=True)
                if sample.returncode == 0 and sample.stdout.strip():
                    peak = max(peak, int(sample.stdout.strip()))
                elif process.poll() is None:
                    raise RuntimeError('RSS sampling failed for a live checker: ' + sample.stderr.strip())
                current = memory()
                minimum = min(minimum, current['host_actually_free_kib'])
                min_percentage = min(min_percentage, current['host_memory_free_percentage'])
                elapsed = time.monotonic() - started
                if peak > GUARDS['rss_limit_kib'] or minimum < GUARDS['host_actually_free_kib_floor'] or min_percentage < GUARDS['host_memory_free_percentage_floor'] or elapsed > GUARDS['additional_time_limit_seconds']:
                    stop = dict(current, rss_kib=peak, seconds=elapsed)
                    log.write('RESOURCE STOP ' + json.dumps(stop) + '\n')
                    break
                time.sleep(GUARDS['sampling_seconds'])
        except BaseException as exception:
            error = repr(exception)
            log.write('MONITOR ERROR ' + error + '\n')
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
            code = process.wait()
        elapsed = round(time.monotonic() - started, 2)
        print('X645377_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
        log.write(f'EXIT {code} seconds {elapsed} peakRSSKiB {peak} minimumActuallyFreeKiB {minimum} minimumFreePercentage {min_percentage}\n')
    text = log_path.read_text()
    empty = all(re.search(re.escape(label) + r'\s*<none>', text) for label in CATEGORIES)
    success = code == 0 and stop is None and error is None and empty and not re.search(r'(^|\n)(?:Error:|Fatal error:)', text)
    manifest['audit'] = {'exit_code': code, 'seconds': elapsed, 'peak_rss_kib': peak,
                         'minimum_host_actually_free_kib': minimum, 'minimum_host_memory_free_percentage': min_percentage,
                         'all_four_assumption_categories_empty': empty, 'resource_stop': stop, 'monitor_error': error,
                         'command': proposal['command'], 'kernel_log': str(log_path), 'kernel_log_sha256': digest(log_path)}
    manifest['audit_pending'] = not success
    manifest['audit_environment'] = proposal['native_environment']
    manifest['audit_checker'] = proposal['native_checker']
    manifest['audit_platform'] = proposal['platform']
    manifest['audit_guards'] = GUARDS
    manifest['native_audit_proposal'] = str(PROPOSAL.relative_to(ROOT))
    manifest['native_audit_proposal_sha256'] = digest(PROPOSAL)
    manifest['preserved_pending_candidate_manifest_sha256'] = proposal['candidate_manifest_sha256']
    manifest['supplemental_files'][str(PROPOSAL.relative_to(ROOT))] = digest(PROPOSAL)
    if success:
        review()
    write(receipt, manifest)
    print('NATIVE5377_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--prepare-only', action='store_true')
    group.add_argument('--review-only', action='store_true')
    group.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    if args.prepare_only:
        prepare()
    elif args.review_only:
        review()
        print('REVIEWED_NATIVE5377_METADATA_ONLY;5377 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()


if __name__ == '__main__':
    main()
