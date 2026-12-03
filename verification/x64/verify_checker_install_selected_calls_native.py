#!/usr/bin/env python3
"""Audit eight installation dispatch proofs with four disjoint object stores.
Only --audit launches the independent kernel. There are no Docker actions.
"""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
OBJECTS = NATIVE / 'x64-install-selected-calls5506'
WORK = NATIVE / 'x64-install-selected-calls-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
SELECTION_OBJECTS = NATIVE / 'x64-install-selection5498'
PRIOR = SCRIPTS / 'checker-install-selection-checkpoint.json'
GENERATED = SCRIPTS / 'generated/install-selected-calls'
INPUTS = ROOT / 'verification/logs/x64-install-selected-calls-audit-input-map.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-selected-calls-native-audit-proposal.json'
ATTEMPTS = ROOT / 'verification/logs/x64-install-selected-calls-native-firstcheck-attempts.json'
TARGETS = ['AguaLInstallStepGoCode', 'AguaLInstallActions', 'AguaLInstallResultShape', 'AguaLInstallStepGoEntry', 'AguaCheckerInstallStepGoEntry', 'AguaLInstallSelectedCall', 'AguaLCheckerInstallDispatchEntryMeaning', 'AguaLCheckerInstallSelectedCalls']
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

def prior_stores():
    assert digest(PRIOR) == '941c54611326c7fb3a3d2146a92e18106be0786ebc872d4f0658130cd7a709d6'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5498 and len(prior['canonical_object_stores']) == 3
    expected_roots = [str(PRIOR_OBJECTS), str(IMPORT_OBJECTS), str(SELECTION_OBJECTS)]
    assert prior['native_checked_object_roots'] == expected_roots
    seen = set()
    for store, directory, count in zip(prior['canonical_object_stores'], expected_roots, [5377,120,1]):
        assert store['directory'] == directory and len(store['pairs']) == count
        assert not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        assert {p.stem for p in Path(directory).glob('*.vo')} == set(store['pairs'])
        for name, pair in store['pairs'].items():
            assert pair == previous[name]
        check_pairs(Path(directory), store['pairs'])
    assert seen == set(previous)
    check_files({**prior['files'], **prior['supplemental_files']})
    return prior, previous


def evidence():
    archive = json.loads(ATTEMPTS.read_text())
    assert digest(ATTEMPTS) == 'e36354e169416ed125525e37a2fa0dd4a86eec3e88aa434ccb507b72d5876acf'
    assert (archive['attempt_count'], archive['successful_target_count'], archive['ordinary_failures']) == (15,8,7)
    assert (archive['resource_or_monitor_stops'], archive['raw_sample_count'], archive['no_launch_samples']) == (0,15,0)
    assert archive['pending_targets'] == []
    for key in ['source_plan', 'driver', 'original_proposal']:
        raw = archive[key]
        assert hashlib.sha256(raw['raw_text'].encode()).hexdigest() == raw['sha256']
    assert archive['driver']['sha256'] == digest(SCRIPTS / 'compile_install_selected_calls_native.py') == '08c85beaa655986e7ac385709e58245aef05d7f14510bbfcebc2082728740068'
    original_limits = {'seconds':45, 'rss_kib':1258291, 'host_actually_free_kib':2097152,
                       'host_memory_free_percentage':20, 'sampling_seconds':0.05}
    targets, successful, records, samples = {}, [], [], []
    for attempt in archive['attempts']:
        for key in ['receipt','source','log']:
            raw = attempt[key]
            assert hashlib.sha256(raw['raw_text'].encode()).hexdigest() == raw['sha256']
        r = json.loads(attempt['receipt']['raw_text'])
        assert attempt['module'] == r['module'] and r['module'] in TARGETS
        assert attempt['source']['sha256'] == r['source_sha256']
        assert attempt['log']['sha256'] == r['log_sha256']
        assert r['guards'] == original_limits and r['resource_stop'] is None and r['monitor_error'] is None
        assert r['environment']['OCAMLRUNPARAM'] == 'o=20'
        records.append((r['module'],r['source_sha256']))
        if r['exit_code'] == 0:
            assert r['module'] not in targets
            targets[r['module']] = {k:r[k] for k in ['source_sha256','object_sha256']}
            successful.append(r)
            assert archive['successful_targets'][r['module']]['receipt_sha256'] == attempt['receipt']['sha256']
            source = GENERATED / (r['module'] + '.v') if r['module'].startswith('AguaChecker') else ROOT / 'rocq' / (r['module'] + '.v')
            assert digest(source) == r['source_sha256']
    assert list(targets) == TARGETS and len(successful) == 8
    assert all(r['environment'] == successful[0]['environment'] and r['compiler_sha256'] == successful[0]['compiler_sha256'] for r in successful)
    for raw in archive['observations']:
        assert hashlib.sha256(raw['raw_text'].encode()).hexdigest() == raw['sha256']
        observation = json.loads(raw['raw_text'])
        assert observation['captured_free_meets_floor'] and observation['captured_percentage_meets_floor']
        assert observation['helper_sha256'] == archive['driver']['sha256']
        assert observation['unchanged_limits'] == original_limits and observation['required_prelaunch_actually_free_kib'] == 3355443
        samples.append((observation['module'],observation['source_sha256']))
    assert sorted(records) == sorted(samples) and len(samples) == 15
    for raw in archive['helper_receipts']:
        assert hashlib.sha256(raw['raw_text'].encode()).hexdigest() == raw['sha256']
        assert json.loads(raw['raw_text'])['actual_wait_completed']
    check_pairs(WORK, targets)
    return archive, successful[0], targets


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert not set(targets).intersection(previous)
    assert successful['environment'] == prior['audit_environment']
    files = {**prior['files'], **prior['supplemental_files']}
    assert digest(INPUTS) == 'a949fee97ef3eeaf9277b9d7612a4e1dedcd7ab96a171f26d4001c6aafed84b3'
    additions = json.loads(INPUTS.read_text())['files']
    assert len(additions) == 46
    for key, value in additions.items():
        assert key not in files or files[key] == value
        files[key] = value
    for path in [PRIOR, INPUTS, Path(__file__)]:
        key = str(path.relative_to(ROOT)); value = digest(path)
        assert key not in files or files[key] == value
        files[key] = value
    check_files(files)
    provenance = runtime(prior['installed_library_inventory'])
    OBJECTS.mkdir()
    for name in TARGETS:
        for ext in ['.v','.vo']:
            shutil.copyfile(WORK / (name + ext), OBJECTS / (name + ext))
            (OBJECTS / (name + ext)).chmod(0o444)
    stores = prior['canonical_object_stores'] + [{'directory':str(OBJECTS), 'kind':'eight fresh firstchecked targets', 'pairs':targets}]
    manifest = {
        'scope':'Eight fresh modules derive the actual original install_step_go reset/physical-load prefix and definition, theorem and opaque dispatch with exact flags, original pin_in calls and concrete check_decl/install_value invocation. SourceValueInstall guard Results remain concrete; guard success is not assumed or concluded. Initial declaration/name/pin representation and successful invocation premises remain explicit. Concrete callee semantics, live-record ownership and capacity, enclosing installation/checker fold, actual compiler/ABI/ISA/native artifact and final full recursive audit remain open.',
        'full_port_complete':False, 'audit_kind':'eight targets with exact audited dependency reuse; no new imports',
        'dependency_count':5498, 'dependencies':previous, 'prior_audited_pair_count':5498,
        'imported_module_count':0, 'imported_modules':{},
        'inherited_import_scope':'The120 main4418 imports are already part of saved5498; no inherited module is a fresh target.',
        'targets':targets, 'target_modules':TARGETS,
        'manual_target_modules':[n for n in TARGETS if not n.startswith('AguaChecker')],
        'generated_target_modules':['AguaCheckerInstallStepGoEntry'],
        'generated_source_directory':str(GENERATED.relative_to(ROOT)),
        'canonical_object_stores':stores, 'native_checked_object_roots':[s['directory'] for s in stores],
        'object_store_scope':'Four disjoint stores; exact prior three unchanged, only eight new pairs copied. No canonical single-directory claim.',
        'linux_mirror_status':'Host-retained exact objects; no Docker or host-promotion step.',
        'files':files, 'supplemental_files':{}, 'installed_library_inventory':prior['installed_library_inventory'],
        'compilation':{'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0]},
            'compiler':successful['command'][0], 'compiler_sha256':successful['compiler_sha256'],
            'environment':successful['environment'], 'attempt_archive':str(ATTEMPTS.relative_to(ROOT)),
            'attempt_archive_sha256':digest(ATTEMPTS), 'attempt_count':15, 'failed_attempts':7,
            'driver_helpers':{'verification/x64/compile_install_selected_calls_native.py':archive['driver']['sha256']},
            'successful_targets':targets, 'inherited_imports_not_recompiled':{}},
        'recursively_rechecked_standard_roots':prior['recursively_rechecked_standard_roots'],
        'rocq_version':prior['rocq_version'], 'audit_pending':True,
        'prior_checkpoint':str(PRIOR.relative_to(ROOT)), 'prior_checkpoint_sha256':digest(PRIOR),
        'prior_saved_commit':'7a9fdf2364c50b4df590aaed2817669002ce6179',
        'final_recursive_audit_required':True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5506_METADATA_ONLY',len(files),'inputs;5498 prior+8 new targets')


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert manifest['prior_checkpoint_sha256'] == digest(PRIOR)
    assert manifest['dependencies'] == previous and manifest['targets'] == targets
    assert manifest['dependency_count'] == 5498 and manifest['imported_module_count'] == 0 and manifest['imported_modules'] == {}
    expected = prior['canonical_object_stores'] + [{'directory':str(OBJECTS),'kind':'eight fresh firstchecked targets','pairs':targets}]
    assert manifest['canonical_object_stores'] == expected
    assert manifest['native_checked_object_roots'] == [s['directory'] for s in expected]
    for store in expected:
        check_pairs(Path(store['directory']),store['pairs'])
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5506 and set(names) == set(previous) | set(targets)
    check_files(manifest['files'])
    provenance = runtime(manifest['installed_library_inventory'])
    return manifest, provenance


def configuration(manifest, provenance):
    prior = json.loads(PRIOR.read_text())
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    directories = [PRIOR_OBJECTS, IMPORT_OBJECTS, SELECTION_OBJECTS, OBJECTS]
    for directory in directories:
        command += ['-R',str(directory),'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:
        command += ['-norec','ConLeche.'+name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {'status':'prepared for independent review; no checker launched','source_object_pairs':5506,
            'prior_pairs':5498,'audited_imported_pairs':0,'dependency_pairs':5498,'new_targets':TARGETS,
            'frozen_input_count':len(manifest['files']), 'candidate_manifest_sha256':digest(OBJECTS / 'checkpoint.json'),
            'module_inventory_sha256':digest(OBJECTS / 'modules.json'),
            'native_object_directories':[str(p) for p in directories],
            'native_checker':{'path':command[0],'sha256':digest(Path(command[0]))},
            'native_environment':prior['audit_environment'],'command':command,'guards':GUARDS,
            'native_provenance':str(PROVENANCE.relative_to(ROOT)),'native_provenance_sha256':digest(PROVENANCE),
            'native_runtime_artifacts_verified':3705,'byte_identical_linux_libraries':703,
            'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0],'rocq':'9.2.0','ocaml':'5.4.1'},
            'helper_path':str(Path(__file__).relative_to(ROOT)),'helper_sha256':digest(Path(__file__)),
            'scope':manifest['scope']}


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
        print('X645506_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5506_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5506_METADATA_ONLY;5506 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()

if __name__ == "__main__":
    main()
