#!/usr/bin/env python3
"""Freeze and audit actual frontend resources and whole preparation entry.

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
OBJECTS = NATIVE / 'x64-accepted-input5295'
WORK = NATIVE / 'x64-ground-loop-work'
LINUX_MIRROR = '/tmp/conagua-accepted-input5295'
PRIOR = SCRIPTS / 'checker-frontend-prepare-entry-checkpoint.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-accepted-input-native-audit-proposal.json'
SOURCES = ['AguaLFrontAllFileTotal', 'AguaLFrontLineRejectModel', 'AguaLFrontRunCounterBound', 'AguaLFrontRunResultShape', 'AguaLFrontSourceLineFailure', 'AguaLFrontLineRejectWhole', 'AguaLFrontSourceLineReject']
TARGETS = ['AguaLFrontAllFileTotal', 'AguaLFrontLineRejectModel', 'AguaLFrontRunCounterBound', 'AguaLFrontRunResultShape', 'AguaLFrontSourceLineFailure', 'AguaLFrontLineRejectWhole', 'AguaLFrontSourceLineReject', 'AguaCheckerFrontLineAcceptedSource', 'AguaCheckerFrontRunAcceptedLine', 'AguaCheckerFrontRunAcceptedInput', 'AguaCheckerFrontRunAcceptedTail', 'AguaCheckerFrontRetainedAcceptedInput', 'AguaCheckerLoadedFrontendAcceptedInput', 'AguaCheckerEntryAcceptedInput', 'AguaCheckerEntryPreparedAccepted']
BUILD_LOG = ROOT / 'verification/logs/x64-accepted-input-native-build.log'
ATTEMPTS = ROOT / 'verification/logs/x64-accepted-input-native-firstcheck-attempts.json'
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


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists(), 'preserve an existing candidate/proposal'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty'] and prior['audit']['resource_stop'] is None
    previous_pairs = {**prior['dependencies'], **prior['targets']}
    assert len(previous_pairs) == 5280
    previous_root = Path(prior['native_checked_object_root'])
    check_pairs(previous_root, previous_pairs)
    check_pairs(WORK, previous_pairs)
    files = {**prior['files'], **prior['supplemental_files']}
    check_files(files)
    provenance = runtime(prior['installed_library_inventory'])
    old_log = ROOT / 'verification/logs/checker-frontend-prepare-entry-target-kernel.log'
    assert digest(old_log) == prior['audit']['kernel_log_sha256']
    assert all(re.search(re.escape(label) + r'\s*<none>', old_log.read_text()) for label in CATEGORIES)
    OBJECTS.mkdir()
    for name in previous_pairs:
        for suffix in ['.v', '.vo']:
            shutil.copyfile(previous_root / (name + suffix), OBJECTS / (name + suffix))
    reproduced = OBJECTS / 'reproduced'
    reproduced.mkdir()
    for generator in ['front_line_accepted_source_checker.py', 'front_run_accepted_line_checker.py', 'front_run_accepted_input_checker.py', 'front_run_accepted_tail_checker.py', 'front_retained_accepted_input_checker.py', 'loaded_frontend_accepted_input_checker.py', 'entry_accepted_input_checker.py', 'entry_prepared_accepted_checker.py']:
        subprocess.run([sys.executable, str(SCRIPTS / generator), str(reproduced)], check=True)
    for name in SOURCES:
        shutil.copyfile(ROOT / 'rocq' / (name + '.v'), reproduced / (name + '.v'))
    targets = {}
    for name in TARGETS:
        assert digest(WORK / (name + '.v')) == digest(reproduced / (name + '.v'))
        targets[name] = {'source_sha256': digest(WORK / (name + '.v')), 'object_sha256': digest(WORK / (name + '.vo'))}
        assert f"COMPILED {name} SOURCE {targets[name]['source_sha256']} OBJECT {targets[name]['object_sha256']}" in BUILD_LOG.read_text().splitlines()
        for suffix in ['.v', '.vo']:
            shutil.copyfile(WORK / (name + suffix), OBJECTS / (name + suffix))
        for block in re.findall(r'From ConLeche Require Import(.*?)\.', (WORK / (name + '.v')).read_text(), re.S):
            assert set(block.split()) <= set(previous_pairs) | set(TARGETS), name
    attempts = json.loads(ATTEMPTS.read_text())
    assert len(attempts['attempts']) == 22 and attempts['failed_attempts'] == 7 and attempts['successful_targets'] == 15
    assert attempts['guard_stopped_attempts'] == 1
    original = json.loads((ROOT / 'verification/logs/x64-accepted-input-native-firstcheck-proposal.json').read_text())
    assert set(attempts['proposed_sources']) == set(TARGETS)
    for name, source in attempts['proposed_sources'].items():
        assert hashlib.sha256(source['source_text'].encode()).hexdigest() == source['source_sha256'] == original['source_hashes'][name]
    initial = json.loads((ROOT / 'verification/logs/x64-accepted-input-original-metadata-proposal.json').read_text())
    assert set(attempts['initial_proposed_sources']) == set(TARGETS)
    for name, source in attempts['initial_proposed_sources'].items():
        assert hashlib.sha256(source['source_text'].encode()).hexdigest() == source['source_sha256'] == initial['source_hashes'][name]
    for variant in attempts['preserved_uncompiled_source_variants'].values():
        assert hashlib.sha256(variant['source_text'].encode()).hexdigest() == variant['source_sha256']
    for attempt in attempts['attempts']:
        assert hashlib.sha256(attempt['source_text'].encode()).hexdigest() == attempt['source_sha256']
        assert hashlib.sha256(attempt['log_text'].encode()).hexdigest() == attempt['log_sha256']
        assert attempt['log_text'] in BUILD_LOG.read_text()
        assert attempt['monitor_error'] is None
        assert attempt['guards'] == {'seconds':45, 'rss_kib':1258291, 'host_actually_free_kib':2097152, 'host_memory_free_percentage':20, 'sampling_seconds':0.05}
        if attempt['exit_code'] == -15:
            assert attempt['resource_stop'] is not None and attempt['minimum_host_actually_free_kib'] < 2097152
            assert 'object_sha256' not in attempt and 'RESOURCE STOP ' in attempt['log_text']
        else:
            assert attempt['exit_code'] in [0,1] and attempt['resource_stop'] is None
        if attempt['exit_code'] == 0:
            assert attempt['source_sha256'] == targets[attempt['module']]['source_sha256']
            assert attempt['object_sha256'] == targets[attempt['module']]['object_sha256']
    for generator in attempts['proposed_generators'].values():
        assert hashlib.sha256(generator['source_text'].encode()).hexdigest() == generator['source_sha256']
    for path, expected in attempts['driver_helpers'].items():
        assert digest(ROOT / path) == expected
    for attempt in attempts['attempts']:
        assert attempts['driver_helpers'][attempt['driver_helper']] == attempt['driver_helper_sha256']
    additions = [PRIOR, old_log, Path(__file__), BUILD_LOG, ATTEMPTS,
                 ROOT / 'verification/logs/x64-accepted-input-native-firstcheck-proposal.json',
                 ROOT / 'verification/logs/x64-accepted-input-firstcheck-root-review.json']
    additions += [SCRIPTS / name for name in ['front_line_accepted_source_checker.py', 'front_run_accepted_line_checker.py', 'front_run_accepted_input_checker.py', 'front_run_accepted_tail_checker.py', 'front_retained_accepted_input_checker.py', 'loaded_frontend_accepted_input_checker.py', 'entry_accepted_input_checker.py', 'entry_prepared_accepted_checker.py']]
    additions += [ROOT / path for path in attempts['driver_helpers']]
    additions += [ROOT / attempts['prelaunch_observations']]
    observations = json.loads((ROOT / attempts['prelaunch_observations']).read_text())['observations']
    assert digest(ROOT / attempts['prelaunch_observations']) == attempts['prelaunch_observations_sha256']
    assert len(observations) == 22
    for observation in observations:
        assert hashlib.sha256(observation['raw_text'].encode()).hexdigest() == observation['sha256']
        assert json.loads(observation['raw_text']) == observation['value']
        assert observation['value']['helper_sha256'] == digest(SCRIPTS / 'compile_accepted_input_native.py')
    for attempt in attempts['attempts']:
        if 'prelaunch_observation_sha256' in attempt:
            assert any(o['sha256'] == attempt['prelaunch_observation_sha256'] and o['value']['source_sha256'] == attempt['source_sha256'] and o['value']['module'] == attempt['module'] for o in observations)
    assert len(attempts['no_compiler_stops']) == 0
    for stopped in attempts['no_compiler_stops']:
        assert digest(ROOT / stopped['path']) == stopped['sha256']
        assert hashlib.sha256(stopped['raw_text'].encode()).hexdigest() == stopped['sha256']
        assert json.loads(stopped['raw_text']) == stopped['value']
        assert stopped['value']['compiler_launched'] is False and stopped['value']['helper_exit_code'] == 1
        assert stopped['value']['no_process_check']['matching_compiler_or_helper_commands'] == []
        additions += [ROOT / stopped['path']]
    additions += [ROOT / 'verification/logs' / name for name in ['x64-accepted-input-bytes-import-repair-proposal.json', 'x64-accepted-input-bytes-qualification-repair-proposal.json', 'x64-accepted-input-bytes-qualification-root-review.json', 'x64-accepted-input-front-line-diagnostic-repair-proposal.json', 'x64-accepted-input-front-line-diagnostic-root-review.json', 'x64-accepted-input-front-line-equality-repair-proposal.json', 'x64-accepted-input-front-line-equality-root-review.json', 'x64-accepted-input-front-line-fuel-repair-proposal.json', 'x64-accepted-input-front-line-fuel-root-review.json', 'x64-accepted-input-front-line-guard-stop.json', 'x64-accepted-input-loaded-list-repair-proposal.json', 'x64-accepted-input-loaded-list-root-review.json', 'x64-accepted-input-original-metadata-proposal.json', 'x64-accepted-input-root-metadata-review-v2.json', 'x64-accepted-input-run-line-equality-repair-proposal.json', 'x64-accepted-input-run-line-equality-root-review.json', 'x64-accepted-input-source-regeneration-diagnostic.json', 'x64-accepted-input-wrapper-bytes-qualification-repair-proposal.json', 'x64-accepted-input-wrapper-bytes-root-review.json']]
    additions += [ROOT / 'rocq' / (name + '.v') for name in SOURCES]
    for path in additions:
        files[str(path.relative_to(ROOT))] = digest(path)
    generic = json.loads((SCRIPTS / 'front-line-rec-checkpoint.json').read_text())
    manifest = {
        'scope': 'Target-only audit with exact audited dependency reuse. Fifteen proofs connect actual original frontend acceptance to complete source input history: lexical rejection is derived from the literal parser calls, its actual counter is nonwrapping under the explicit physical input-size bound, successful actual loop results exclude malformed/empty return shapes, and the full original loop constructs AllFileInputLines with source state retained. Actual frontend initialization and fuel lifting discharge the parser-history premise at the loaded/check_a entry; the final target yields the decoded complete prepared declaration arena without an AllFileInputLines premise. The physical input-size bound, later source installation and pending-check semantics, actual compiler/ISA/native artifact correspondence and final full recursive audit remain open. Every original/v2 proposed source, generated source lineage, ordinary failure, guarded host-memory stop and raw admission is retained. Removing one unfinished trailing Print Assumptions preserves all theorem/proof bytes; this independent coqchk -o audit still requires all four assumption categories empty. full_port_complete remains false.',
        'full_port_complete': False, 'audit_kind': 'target-only with audited dependency reuse',
        'scope_correction': prior['scope_correction'], 'inherited_import_scope_correction': prior['inherited_import_scope_correction'],
        'canonical_object_root': LINUX_MIRROR, 'native_checked_object_root': str(OBJECTS),
        'dependency_count': 5280, 'dependencies': previous_pairs, 'targets': targets, 'target_modules': TARGETS,
        'files': files,
        'supplemental_files': {str(ATTEMPTS.relative_to(ROOT)): digest(ATTEMPTS), str(BUILD_LOG.relative_to(ROOT)): digest(BUILD_LOG)},
        'installed_library_inventory': prior['installed_library_inventory'],
        'compilation': {'platform': {'system': platform.system(), 'machine': platform.machine(), 'macos': platform.mac_ver()[0]},
                        'compiler': str(Path(provenance['prefix']) / 'bin/coqc'),
                        'compiler_sha256': digest(Path(provenance['prefix']) / 'bin/coqc'),
                        'environment': attempts['attempts'][-1]['environment'],
                        'attempt_archive': str(ATTEMPTS.relative_to(ROOT)), 'attempt_archive_sha256': digest(ATTEMPTS),
                        'attempt_count': 22, 'driver_helpers': attempts['driver_helpers'], 'successful_targets': targets,
                        'linux_mirror_scope': 'Exact copies of the native-compiled objects; no Linux recompilation claimed.'},
        'recursively_rechecked_standard_roots': prior['recursively_rechecked_standard_roots'],
        'rocq_version': prior['rocq_version'], 'audit_pending': True,
        'bases': [
            {'label': 'generic2181', 'canonical_directory': generic['canonical_object_root'],
             'checkpoint': 'verification/x64/front-line-rec-checkpoint.json',
             'checkpoint_sha256': digest(SCRIPTS / 'front-line-rec-checkpoint.json'),
             'kernel_log': generic['kernel_log'], 'kernel_log_sha256': digest(ROOT / generic['kernel_log']), 'module_count': 2181},
            {'label': 'expression5280', 'canonical_directory': prior['canonical_object_root'],
             'checkpoint': str(PRIOR.relative_to(ROOT)), 'checkpoint_sha256': digest(PRIOR),
             'kernel_log': str(old_log.relative_to(ROOT)), 'kernel_log_sha256': digest(old_log), 'module_count': 5280}]
    }
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous_pairs) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5295_METADATA_ONLY', len(files), 'frozen inputs;5280 prior pairs+15 targets;703 libraries', flush=True)


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert len(manifest['dependencies']) == 5280 and list(manifest['targets']) == TARGETS
    pairs = {**manifest['dependencies'], **manifest['targets']}
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5295 and set(names) == set(pairs)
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
    return {'status': 'prepared for independent review; no checker launched', 'source_object_pairs': 5295,
            'prior_pairs': 5280, 'new_targets': TARGETS, 'frozen_input_count': len(manifest['files']),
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
        print('X645295_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5295_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5295_METADATA_ONLY;5295 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()


if __name__ == '__main__':
    main()
