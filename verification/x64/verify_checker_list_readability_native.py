#!/usr/bin/env python3
"""Independently check all twenty-five pending declaration/interner modules."""
import argparse, ast, collections, fcntl, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
DECL_PATH = SCRIPTS / 'verify_checker_install_declaration_native.py'

def digest(path):
    with path.open('rb') as stream:
        fcntl.fcntl(stream.fileno(), 48, 1)  # Darwin F_NOCACHE, read-only descriptor.
        return hashlib.file_digest(stream, 'sha256').hexdigest()

assert digest(DECL_PATH) == '71e3ec644ff41fc1b16f4c61e14854ea92db383d762c85e72d06717c0340c263'
spec = importlib.util.spec_from_file_location('declaration_audit', DECL_PATH)
decl = importlib.util.module_from_spec(spec)
spec.loader.exec_module(decl)
base = decl.base
# Only streamed I/O caching changes in reused identity verification functions.
decl.digest = digest
base.digest = digest
OBJECTS = NATIVE / 'x64-install-list-readability5581'
WORK = NATIVE / 'x64-guard-small-uncached-work'
POOL_WORK = NATIVE / 'x64-install-guard-pool-work'
POOL_ARCHIVE = ROOT / 'verification/logs/x64-install-guard-pool-native-firstcheck-attempts.json'
GUARD_ARCHIVE = ROOT / 'verification/logs/x64-guard-small-native-firstcheck-attempts.json'
STATE_WORK = NATIVE / 'x64-str-ls1-bounds-work'
STATE_ARCHIVE = ROOT / 'verification/logs/x64-str-ls1-state-native-firstcheck-attempts.json'
STATE_TARGETS = ['AguaLStrLs1Bounds', 'AguaLStrLs1SourceState']
GROWTH_WORK = NATIVE / 'x64-str-ls1-core-growth-work'
GROWTH_ARCHIVE = ROOT / 'verification/logs/x64-str-ls1-core-growth-native-firstcheck-attempts.json'
GROWTH_TARGETS = ['AguaLCoreGrowth', 'AguaLStrLs1Room', 'AguaLInternLsCoreGrowth', 'AguaLStrLs1CoreGrowth']
READABLE_WORK = NATIVE / 'x64-str-ls1-lists-readable-work'
READABLE_ARCHIVE = ROOT / 'verification/logs/x64-str-ls1-lists-readable-native-firstcheck-attempts.json'
READABLE_TARGETS = ['AguaLUniverseListInternOrigins', 'AguaLStrLs1ListsReadable']
KERNEL_POLICY = ROOT / 'verification/logs/x64-list-readability-small-kernel-policy-review.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-list-readability-native-audit-proposal.json'
POOL_TARGETS = ['AguaLStrLs1Pool', 'AguaLStrLs1Execution']
GUARD_TARGETS = ['AguaLInternLsPreservation', 'AguaLStrLs1Preservation', 'AguaLStrLs1Readback',
                 'AguaLUniverseListHandleBounds', 'AguaLInternLsHandleFit',
                 'AguaLInternLsPhysicalMeaning', 'AguaLStrLs1LevelMeaning']
ADDITIONAL = POOL_TARGETS + GUARD_TARGETS + STATE_TARGETS + GROWTH_TARGETS + READABLE_TARGETS
TARGETS = decl.TARGETS + ADDITIONAL
GUARDS = dict(decl.GUARDS, rss_limit_kib=786432, host_actually_free_kib_floor=1048576,
              host_memory_free_percentage_floor=50, sampling_seconds=0.05)
CATEGORIES = decl.CATEGORIES
memory, write = decl.memory, decl.write
SCOPE = (decl.SCOPE + ' Actual loaded intern_ls and str_ls1 additionally preserve old name, level '
         'and expression observations and complete expression readback, extend observed universe-list '
         'columns, derive the returned handle bound from probe slots and store counts, and return a '
         'physically readable singleton decoding to the incoming level. Actual str_ls1 also preserves '
         'name/literal/list allocation bounds, complete old expression stores, and EightSourceState '
         'with all concrete source ID meanings. Actual str_ls1 also satisfies the physical CoreStackKept '
         'and CorePoolGrew contracts, preserves CoreModeOK, and keeps all high arrays and non-list '
         'controls; level/list count monotonicity and the successful capacity check are derived. '
         'Every valid physical list after str_ls1 also has a concrete readback when all prior valid '
         'lists and the input level read back; post-intern list origins are derived. Complete '
         'semantic CoreS/CoreRef, allocating guard composition, sufficient '
         'fuel/bounds and final installation still remain open. No full-port or '
         'native-x64 conclusion is asserted.')


def additional_evidence(path, expected, modules, work, limits, first, failures, prelaunch_stops, resource_failures=0, superseded_successes=0):
    assert digest(path) == expected
    archive = json.loads(path.read_text())
    base.check_files(archive['files'])
    assert archive['ordered_targets'] == modules
    directory = ROOT / archive['attempt_directory']
    targets, attempts, failed = {}, [], 0
    resources, superseded = 0, 0
    for source in sorted(directory.glob('*-attempt*.json')):
        q = json.loads(source.read_text())
        name = q['module']
        assert name in modules and q['guards'] == limits
        assert digest(source.with_suffix('.v')) == q['source_sha256']
        assert digest(source.with_suffix('.log')) == q['log_sha256']
        assert q['compiler_sha256'] == first['compiler_sha256'] and q['environment'] == first['environment']
        assert q['monitor_error'] is None
        attempts.append((name, q['source_sha256']))
        if q['resource_stop'] is not None:
            # These pinned historical failures were deadline stops only, never accepted.
            assert q['exit_code'] == -15 and q['resource_stop']['seconds'] > limits['seconds']
            assert q['seconds'] >= limits['seconds'] and q['peak_rss_kib'] <= limits['rss_kib']
            assert q['minimum_host_actually_free_kib'] >= limits['host_actually_free_kib']
            assert q['minimum_host_memory_free_percentage'] >= limits['host_memory_free_percentage']
            resources += 1
            continue
        assert q['seconds'] <= limits['seconds'] and q['peak_rss_kib'] <= limits['rss_kib']
        assert q['minimum_host_actually_free_kib'] >= limits['host_actually_free_kib']
        assert q['minimum_host_memory_free_percentage'] >= limits['host_memory_free_percentage']
        if q['exit_code'] == 0:
            if name in targets:
                superseded += 1
            targets[name] = {k: q[k] for k in ['source_sha256', 'object_sha256']}
            assert 'Closed under the global context' in source.with_suffix('.log').read_text()
        else:
            assert q['exit_code'] == 1
            failed += 1
    samples, stops = [], 0
    for source in sorted((directory / 'prelaunch-observations').glob('*.json')):
        q = json.loads(source.read_text())
        assert q['unchanged_limits'] == limits
        assert digest(Path(q['helper_path'])) == q['helper_sha256']
        assert q['required_prelaunch_actually_free_kib'] == limits['rss_kib'] + limits['host_actually_free_kib']
        if q['captured_free_meets_floor'] and q['captured_percentage_meets_floor']:
            assert q['memory_sample']['host_actually_free_kib'] >= q['required_prelaunch_actually_free_kib']
            assert q['memory_sample']['host_memory_free_percentage'] >= limits['host_memory_free_percentage']
            samples.append((q['module'], q['source_sha256']))
        else:
            stops += 1
    assert collections.Counter(samples) == collections.Counter(attempts)
    assert failed == failures and stops == prelaunch_stops
    assert resources == resource_failures and superseded == superseded_successes
    assert set(targets) == set(modules) and len(attempts) == len(modules) + failures + resource_failures + superseded_successes
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    for name in modules:
        assert digest(ROOT / 'rocq' / (name + '.v')) == targets[name]['source_sha256']
        source = (ROOT / 'rocq' / (name + '.v')).read_text()
        assert clean(source) == clean((ROOT / archive['originals'][name]).read_text())
        assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b', source)
    assert {p.stem for p in work.glob('*.vo')} == set(modules)
    base.check_pairs(work, targets)
    return archive, targets


def evidence():
    prior, previous, six_archive, declaration_archive, first, declarations = decl.evidence()
    pool_limits = dict(seconds=45, rss_kib=524288, host_actually_free_kib=1048576,
                       host_memory_free_percentage=20, sampling_seconds=0.05)
    guard_limits = dict(pool_limits, rss_kib=393216, host_memory_free_percentage=50)
    pool_archive, pool = additional_evidence(POOL_ARCHIVE,
        'c2bd66be2e259b3f014ce73ffcc5e66b2d997d9e51fd798cf9ef6ac31f0a0e0e',
        POOL_TARGETS, POOL_WORK, pool_limits, first, 10, 0)
    guard_archive, guards = additional_evidence(GUARD_ARCHIVE,
        '911f589e8cd2d35fcb5bbe1fd72133456a5f1c0ac4bbc8d0ecf4128561afac92',
        GUARD_TARGETS, WORK, guard_limits, first, 2, 1)
    state_archive, states = additional_evidence(STATE_ARCHIVE,
        '502f515f6d71c9e977e55226fe8bd79cd5393cd0ad2cef7e244072c8cb2e6f47',
        STATE_TARGETS, STATE_WORK, guard_limits, first, 0, 1)
    growth_archive, growth = additional_evidence(GROWTH_ARCHIVE,
        'c84af474d1fcdf3903f04cb283e94ca16821c1c4c02a7272b03a61ab612f0757',
        GROWTH_TARGETS, GROWTH_WORK, guard_limits, first, 3, 0)
    readable_archive, readable = additional_evidence(READABLE_ARCHIVE,
        '06a90273149fbd7fe1afbf774ad6bdf281ead6320673c7c1933244732175af8b',
        READABLE_TARGETS, READABLE_WORK, guard_limits, first, 3, 0, 2, 1)
    policy = json.loads(KERNEL_POLICY.read_text())
    assert policy['guards'] == GUARDS and policy['actual_free_admission_kib'] == 1835008
    targets = {**declarations, **pool, **guards, **states, **growth, **readable}
    assert len(targets) == len(TARGETS) == 25 and set(previous).isdisjoint(targets)
    base.check_pairs(decl.OBJECTS, {name: declarations[name] for name in decl.ADDITIONAL})
    pending = json.loads((decl.OBJECTS / 'checkpoint.json').read_text())
    assert pending['audit_pending'] and 'audit' not in pending
    assert pending['targets'] == declarations and pending['dependencies'] == previous
    return prior, previous, [six_archive, declaration_archive, pool_archive, guard_archive, state_archive, growth_archive, readable_archive], first, targets


def stores(prior, targets):
    return decl.stores(prior, targets) + [
        {'directory': str(OBJECTS), 'kind': 'seventeen fresh pool/interner/source-state/core-growth/readability targets',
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
            'source_object_pairs': 5581, 'prior_pairs': 5556, 'new_targets': TARGETS,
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
    prior, previous, archives, first, targets = evidence()
    files = {**prior['files'], **prior['supplemental_files']}
    for archive in archives:
        files.update(archive['files'])
    for path in [base.PRIOR, base.ATTEMPTS, decl.ATTEMPTS, POOL_ARCHIVE, GUARD_ARCHIVE, STATE_ARCHIVE, GROWTH_ARCHIVE, READABLE_ARCHIVE, KERNEL_POLICY, DECL_PATH, Path(__file__)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    base.check_files(files)
    provenance = base.runtime(prior['installed_library_inventory'])
    OBJECTS.mkdir()
    for name in ADDITIONAL:
        for suffix in ['.v', '.vo']:
            target = OBJECTS / (name + suffix)
            shutil.copyfile((POOL_WORK if name in POOL_TARGETS else STATE_WORK if name in STATE_TARGETS else GROWTH_WORK if name in GROWTH_TARGETS else READABLE_WORK if name in READABLE_TARGETS else WORK) / target.name, target)
            target.chmod(0o444)
    canonical = stores(prior, targets)
    manifest = {'scope': SCOPE, 'full_port_complete': False, 'audit_pending': True,
        'audit_kind': 'twenty-five fresh targets with exact audited dependency reuse; no new imports',
        'dependency_count': 5556, 'dependencies': previous, 'prior_audited_pair_count': 5556,
        'imported_module_count': 0, 'imported_modules': {}, 'targets': targets, 'target_modules': TARGETS,
        'manual_target_modules': TARGETS, 'generated_target_modules': [], 'canonical_object_stores': canonical,
        'native_checked_object_roots': [store['directory'] for store in canonical],
        'object_store_scope': 'Thirteen disjoint stores: ten previously audited, six CI, two declaration, seventeen pool/interner/source-state/core-growth/readability targets. All twenty-five fresh targets checked explicitly.',
        'files': files, 'supplemental_files': {}, 'installed_library_inventory': prior['installed_library_inventory'],
        'compilation': {'compiler': first['command'][0], 'compiler_sha256': first['compiler_sha256'],
            'environment': first['environment'], 'successful_targets': targets,
            'attempt_archives': {str(p.relative_to(ROOT)): digest(p) for p in [base.ATTEMPTS, decl.ATTEMPTS, POOL_ARCHIVE, GUARD_ARCHIVE, STATE_ARCHIVE, GROWTH_ARCHIVE, READABLE_ARCHIVE]},
            'notation_import_exception': archives[0]['notation_import_exception'],
            'small_compiler_policy_review': 'verification/logs/x64-guard-small-uncached-policy-review.json'},
        'recursively_rechecked_standard_roots': prior['recursively_rechecked_standard_roots'],
        'rocq_version': prior['rocq_version'], 'prior_checkpoint': str(base.PRIOR.relative_to(ROOT)),
        'prior_checkpoint_sha256': digest(base.PRIOR), 'prior_saved_commit': '440caff8862310cd4b04aea283c2eca2cf2cbf5e',
        'pending_declaration_candidate_sha256': digest(decl.OBJECTS / 'checkpoint.json'),
        'kernel_policy_review': str(KERNEL_POLICY.relative_to(ROOT)),
        'kernel_policy_review_sha256': digest(KERNEL_POLICY),
        'final_recursive_audit_required': True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5581_METADATA_ONLY; 5556 audited pairs plus twenty-five fresh targets')


def review():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    prior, previous, archives, first, targets = evidence()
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
    assert len(names) == len(set(names)) == 5581 and set(names) == seen
    base.check_files(manifest['files'])
    provenance = base.runtime(manifest['installed_library_inventory'])
    proposal = json.loads(PROPOSAL.read_text())
    assert {k: v for k, v in proposal.items() if k != 'preparation_host_memory'} == configuration(manifest, provenance)
    return manifest, proposal


def audit():
    manifest, proposal = review()
    before = memory()
    number = 1
    while (OBJECTS / f'prelaunch-observation{number:02d}.json').exists():
        number += 1
    write(OBJECTS / f'prelaunch-observation{number:02d}.json',
          {'status': 'Before admission; no checker launched', 'memory': before,
           'guards': GUARDS, 'helper_sha256': digest(Path(__file__)),
           'required_actually_free_kib': GUARDS['host_actually_free_kib_floor'] + GUARDS['rss_limit_kib']})
    print('PRESERVED_KERNEL_PRELAUNCH', json.dumps(before, sort_keys=True), flush=True)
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
        print('X645581_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5581_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5581_METADATA_ONLY; no checker launched')
    else:
        audit()
