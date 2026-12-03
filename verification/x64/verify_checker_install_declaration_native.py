#!/usr/bin/env python3
"""Independently check eight fresh CI/declaration modules against 5556 audited pairs."""
import argparse, collections, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
BASE_PATH = SCRIPTS / 'verify_checker_install_ci_denotation_native.py'
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
assert digest(BASE_PATH) == '6f96973c9471b95bb66afa2b0b1685dd3050d76eff6c4dfff853372a3326c4c7'
spec = importlib.util.spec_from_file_location('ci_denotation_audit', BASE_PATH)
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
OBJECTS = NATIVE / 'x64-install-declaration5564'
WORK = NATIVE / 'x64-install-ci-declaration-work'
ATTEMPTS = ROOT / 'verification/logs/x64-install-declaration-native-firstcheck-attempts.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-declaration-native-audit-proposal.json'
ADDITIONAL = ['AguaLErecCiDeclarationMeaning', 'AguaLInstallDeclarationMeaning']
TARGETS = base.TARGETS + ADDITIONAL
GUARDS = base.GUARDS
CATEGORIES = base.CATEGORIES
memory, write = base.memory, base.write
SCOPE = ('Actual iw_reset preserves represented declaration rows; erec_ci preserves the '
         'name/level/expression graphs and decodes the constant name, parameter list, type, '
         'ordinary kind, definition body and reducibility hint. An actual loaded '
         'install_step_go deferred branch derives its stepCI selection from the retained '
         'tag/pin trace and yields the intermediate ordinary constant meaning. Successful '
         'incoming source execution and graph observations remain explicit. Later allocating '
         'guards, final installed environment, full install fold, inductive/constructor/recursor '
         'layouts, sufficient fuel/bounds, compiler/ABI/ISA/native correspondence, and final '
         'recursive audit remain open. This is partial AguaL semantics, not a native x64 endpoint.')


def evidence():
    prior, previous = base.prior_stores()
    six_archive, first, six = base.evidence()
    assert digest(ATTEMPTS) == '3166d12674754e2cfaf54caede6b5e68a403655803be19017f7f9c5213735af0'
    archive = json.loads(ATTEMPTS.read_text())
    base.check_files(archive['files'])
    assert archive['ordered_targets'] == ADDITIONAL
    directory = ROOT / archive['attempt_directory']
    limits = archive['compiler_guard_history']
    original = dict(seconds=45, rss_kib=524288, host_actually_free_kib=2097152,
                    host_memory_free_percentage=20, sampling_seconds=0.05)
    reduced = dict(original, host_actually_free_kib=1048576)
    assert limits == {'original': original, 'reviewed_small_compiler': reduced}
    old = (SCRIPTS / 'compile_install_declaration_native_v2.py').read_text()
    new = (SCRIPTS / 'compile_install_declaration_native_v3.py').read_text()
    assert new.replace("'host_actually_free_kib': 1048576", "'host_actually_free_kib': 2097152") == old
    helpers = {digest(SCRIPTS / name) for name in [
        'compile_install_ci_declaration_native.py', 'compile_install_declaration_native_v2.py',
        'compile_install_declaration_native_v3.py']}
    targets, attempts, ordinary_failures, stops = {}, [], 0, 0
    for path in sorted(directory.glob('Agua*-attempt*.json')):
        q = json.loads(path.read_text())
        name = q['module']
        assert name in ADDITIONAL and q['guards'] in [original, reduced]
        assert digest(path.with_suffix('.v')) == q['source_sha256']
        assert digest(path.with_suffix('.log')) == q['log_sha256']
        assert q['monitor_error'] is None
        assert q['environment'] == first['environment'] and q['compiler_sha256'] == first['compiler_sha256']
        attempts.append((name, q['source_sha256'], q['guards']['host_actually_free_kib']))
        if q['resource_stop'] is not None:
            assert name == ADDITIONAL[1] and q['exit_code'] == -15
            assert q['resource_stop']['host_actually_free_kib'] < reduced['host_actually_free_kib']
            stops += 1
        else:
            assert q['seconds'] <= q['guards']['seconds'] and q['peak_rss_kib'] <= q['guards']['rss_kib']
            assert q['minimum_host_actually_free_kib'] >= q['guards']['host_actually_free_kib']
            assert q['minimum_host_memory_free_percentage'] >= 20
            if q['exit_code'] == 0:
                assert name not in targets and q['guards'] == reduced
                targets[name] = {k: q[k] for k in ['source_sha256', 'object_sha256']}
                assert digest(ROOT / 'rocq' / (name + '.v')) == q['source_sha256']
            else:
                assert q['exit_code'] == 1
                ordinary_failures += 1
    assert len(attempts) == 10 and len(targets) == 2 and ordinary_failures == 7 and stops == 1
    samples, prelaunch_stops = [], 0
    for path in sorted((directory / 'prelaunch-observations').glob('*.json')):
        q = json.loads(path.read_text())
        assert q['helper_sha256'] in helpers and q['unchanged_limits'] in [original, reduced]
        floor = q['unchanged_limits']['host_actually_free_kib']
        assert q['required_prelaunch_actually_free_kib'] == floor + 524288
        if q['captured_free_meets_floor'] and q['captured_percentage_meets_floor']:
            assert q['memory_sample']['host_actually_free_kib'] >= floor + 524288
            samples.append((q['module'], q['source_sha256'], floor))
        else:
            prelaunch_stops += 1
    assert collections.Counter(attempts) == collections.Counter(samples) and prelaunch_stops == 2
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in ADDITIONAL:
        current = (ROOT / 'rocq' / (name + '.v')).read_text()
        assert clean(current) == clean((ROOT / archive['originals'][name]).read_text())
        assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b', current)
    base.check_pairs(WORK, targets)
    base.check_pairs(base.OBJECTS, six)
    candidate = base.OBJECTS / 'checkpoint.json'
    assert digest(candidate) == '04d91ea01866ee8c9c0e0c20f0cecb0d8cb151481ca9833c1bb727671c37dda0'
    pending = json.loads(candidate.read_text())
    assert pending['audit_pending'] and 'audit' not in pending
    assert pending['dependencies'] == previous and pending['targets'] == six
    assert set(targets).isdisjoint(six) and set(previous).isdisjoint(set(six) | set(targets))
    assert first['environment'] == prior['audit_environment']
    return prior, previous, six_archive, archive, first, {**six, **targets}


def stores(prior, targets):
    return prior['canonical_object_stores'] + [
        {'directory': str(base.OBJECTS), 'kind': 'six fresh CI-denotation targets',
         'pairs': {name: targets[name] for name in base.TARGETS}},
        {'directory': str(OBJECTS), 'kind': 'two fresh ordinary-declaration targets',
         'pairs': {name: targets[name] for name in ADDITIONAL}}]


def configuration(manifest, provenance):
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    for directory in manifest['native_checked_object_roots']:
        command += ['-R', directory, 'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:
        command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    prior = json.loads(base.PRIOR.read_text())
    return {'status': 'prepared for independent review; no checker launched',
            'source_object_pairs': 5564, 'prior_pairs': 5556, 'new_targets': TARGETS,
            'candidate_manifest_sha256': digest(OBJECTS / 'checkpoint.json'),
            'module_inventory_sha256': digest(OBJECTS / 'modules.json'),
            'native_checker': {'path': command[0], 'sha256': digest(Path(command[0]))},
            'command': command, 'native_environment': prior['audit_environment'], 'guards': GUARDS,
            'helper_path': str(Path(__file__).relative_to(ROOT)), 'helper_sha256': digest(Path(__file__)),
            'native_provenance_sha256': digest(base.PROVENANCE), 'native_runtime_artifacts_verified': 3705,
            'byte_identical_linux_libraries': 703,
            'platform': {'system': platform.system(), 'machine': platform.machine(),
                         'macos': platform.mac_ver()[0], 'rocq': '9.2.0', 'ocaml': '5.4.1'},
            'scope': SCOPE}


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous, six_archive, archive, first, targets = evidence()
    files = {**prior['files'], **prior['supplemental_files'], **six_archive['files'], **archive['files']}
    for path in [base.PRIOR, base.ATTEMPTS, ATTEMPTS, BASE_PATH, Path(__file__)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    base.check_files(files)
    provenance = base.runtime(prior['installed_library_inventory'])
    OBJECTS.mkdir()
    for name in ADDITIONAL:
        for suffix in ['.v', '.vo']:
            target = OBJECTS / (name + suffix)
            shutil.copyfile(WORK / target.name, target)
            target.chmod(0o444)
    canonical = stores(prior, targets)
    manifest = {'scope': SCOPE, 'full_port_complete': False, 'audit_pending': True,
        'audit_kind': 'eight fresh targets with exact audited dependency reuse; no new imports',
        'dependency_count': 5556, 'dependencies': previous, 'prior_audited_pair_count': 5556,
        'imported_module_count': 0, 'imported_modules': {}, 'targets': targets, 'target_modules': TARGETS,
        'manual_target_modules': TARGETS, 'generated_target_modules': [], 'canonical_object_stores': canonical,
        'native_checked_object_roots': [store['directory'] for store in canonical],
        'object_store_scope': 'Twelve disjoint stores: ten previously audited, six pending targets, two new targets. All eight fresh targets checked explicitly.',
        'linux_mirror_status': 'Host-retained exact objects; no Docker or host-promotion step.',
        'files': files, 'supplemental_files': {}, 'installed_library_inventory': prior['installed_library_inventory'],
        'compilation': {'compiler': first['command'][0], 'compiler_sha256': first['compiler_sha256'],
            'environment': first['environment'], 'successful_targets': targets,
            'attempt_archives': {str(p.relative_to(ROOT)): digest(p) for p in [base.ATTEMPTS, ATTEMPTS]},
            'attempt_count': 25, 'ordinary_failed_attempts': 16, 'resource_stopped_attempts': 1,
            'no_launch_stops': 3, 'raw_sample_count': 28,
            'notation_import_exception': six_archive['notation_import_exception'],
            'small_compiler_policy_review': 'verification/logs/x64-install-declaration-small-compiler-memory-review-v3.json'},
        'recursively_rechecked_standard_roots': prior['recursively_rechecked_standard_roots'],
        'rocq_version': prior['rocq_version'], 'prior_checkpoint': str(base.PRIOR.relative_to(ROOT)),
        'prior_checkpoint_sha256': digest(base.PRIOR), 'prior_saved_commit': '440caff8862310cd4b04aea283c2eca2cf2cbf5e',
        'pending_six_candidate_sha256': digest(base.OBJECTS / 'checkpoint.json'), 'final_recursive_audit_required': True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5564_METADATA_ONLY; 5556 audited pairs plus eight fresh targets')


def review():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    prior, previous, six_archive, archive, first, targets = evidence()
    assert manifest['dependencies'] == previous and manifest['targets'] == targets
    expected = stores(prior, targets)
    assert manifest['canonical_object_stores'] == expected
    assert manifest['native_checked_object_roots'] == [store['directory'] for store in expected]
    seen = set()
    for store in expected:
        directory = Path(store['directory'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        assert seen.isdisjoint(store['pairs'])
        seen.update(store['pairs'])
        base.check_pairs(directory, store['pairs'])
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5564 and set(names) == seen
    base.check_files(manifest['files'])
    provenance = base.runtime(manifest['installed_library_inventory'])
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
        print('X645564_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5564_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)


if __name__ == '__main__':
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
        print('REVIEWED_NATIVE5564_METADATA_ONLY; no checker launched')
    else:
        audit()
