#!/usr/bin/env python3
"""Audit seven retained trace and selective reset proofs with ten disjoint object stores.
Only --audit launches the independent kernel. There are no Docker actions.
"""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
OBJECTS = NATIVE / 'x64-install-reset-trace5556'
WORK = NATIVE / 'x64-install-reset-trace-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
SELECTION_OBJECTS = NATIVE / 'x64-install-selection5498'
DISPATCH_OBJECTS = NATIVE / 'x64-install-selected-calls5506'
CALLEE_OBJECTS = NATIVE / 'x64-erec-callees5514'
ENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'
FIELDS_OBJECTS = NATIVE / 'x64-erec-record-fields5530'
VALUE_OBJECTS = NATIVE / 'x64-install-value-protection5541'
RETURN_OBJECTS = NATIVE / 'x64-install-return-records5549'
PRIOR = SCRIPTS / 'checker-install-return-records-checkpoint.json'
GENERATED = SCRIPTS / 'generated/install-reset-trace'
INPUTS = ROOT / 'verification/logs/x64-install-reset-trace-audit-input-map.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-reset-trace-native-audit-proposal.json'
ATTEMPTS = ROOT / 'verification/logs/x64-install-reset-trace-native-firstcheck-attempts.json'
TARGETS = ['AguaLInstallBranchTrace', 'AguaLInstallPinFrame', 'AguaLInstallStepGoTrace', 'AguaLIwReset', 'AguaCheckerIwReset', 'AguaLIwResetGraph', 'AguaLInstallResetTrace']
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
    assert digest(PRIOR) == 'ffc99a8c0bb5aca719b3eb3c612787429650379f4c4e065635ecbac42c13b6ec'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5549 and len(prior['canonical_object_stores']) == 9
    expected_roots = [str(PRIOR_OBJECTS), str(IMPORT_OBJECTS), str(SELECTION_OBJECTS), str(DISPATCH_OBJECTS), str(CALLEE_OBJECTS), str(ENCLOSING_OBJECTS), str(FIELDS_OBJECTS), str(VALUE_OBJECTS), str(RETURN_OBJECTS)]
    assert prior['native_checked_object_roots'] == expected_roots
    seen = set()
    for store, directory, count in zip(prior['canonical_object_stores'], expected_roots, [5377,120,1,8,8,8,8,11,8]):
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
    from collections import Counter
    archive = json.loads(ATTEMPTS.read_text())
    assert digest(ATTEMPTS) == '29ab517b09b3327e19ab4ae5205cd999941e7e19350450b4e045c44744d26642'
    assert (archive['attempt_count'],archive['successful_target_count'],archive['ordinary_failures']) == (11,7,4)
    assert (archive['resource_or_monitor_stops'],archive['raw_sample_count'],archive['no_launch_samples']) == (0,11,0)
    assert archive['pending_targets'] == [] and archive['ordered_targets'] == TARGETS
    def raw(value):
        assert hashlib.sha256(value['raw_text'].encode()).hexdigest()==value['sha256']
        return value['raw_text']
    limits={'seconds':45,'rss_kib':524288,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
    profiles={};environment=None
    for cohort in archive['cohorts']:
        plan=json.loads(raw(cohort['source_plan']));proposal=json.loads(raw(cohort['proposal']));raw(cohort['driver'])
        assert cohort['driver']['sha256']==plan['helper_sha256']==digest(SCRIPTS/('compile_'+cohort['name'].replace('-','_')+'_native.py'))
        assert proposal['guards']==limits and proposal['prior_pairs']==5549 and proposal['additional_imports']==0
        assert plan['modules']==cohort['targets'] and plan['resource_guards']==limits
        if environment is None:environment=proposal['environment']
        else:assert environment==proposal['environment']
        terminal=json.loads(raw(cohort['terminal']));assert terminal['cohort_or_compiler_matches']==[]
        profiles[cohort['driver']['sha256']]=limits
    targets,successful,records,samples,failures={ },[],[],[],[]
    for attempt in archive['attempts']:
        r=json.loads(raw(attempt['receipt']));raw(attempt['source']);raw(attempt['log'])
        assert attempt['module']==r['module'] and r['module'] in TARGETS
        assert attempt['source']['sha256']==r['source_sha256'] and attempt['log']['sha256']==r['log_sha256']
        assert r['guards']==limits and r['monitor_error'] is None and r['resource_stop'] is None
        assert r['environment']==environment and r['seconds']<=45 and r['peak_rss_kib']<=524288
        assert r['minimum_host_actually_free_kib']>=2097152 and r['minimum_host_memory_free_percentage']>=20
        records.append((r['module'],r['source_sha256']))
        if r['exit_code']!=0:
            assert r['exit_code']==1;failures.append(r['module'])
        else:
            assert r['module'] not in targets
            targets[r['module']]={k:r[k] for k in ['source_sha256','object_sha256']};successful.append(r)
            assert archive['successful_targets'][r['module']]['receipt_sha256']==attempt['receipt']['sha256']
            assert digest(ROOT/'rocq'/(r['module']+'.v'))==r['source_sha256']
    assert failures==['AguaLInstallBranchTrace','AguaLInstallPinFrame','AguaLIwReset','AguaLIwResetGraph']
    assert list(targets)==TARGETS and len(records)==11
    assert all(r['environment']==successful[0]['environment'] and r['compiler_sha256']==successful[0]['compiler_sha256'] for r in successful)
    for item in archive['observations']:
        o=json.loads(raw(item));assert profiles[o['helper_sha256']]==limits
        assert o['unchanged_limits']==limits and o['required_prelaunch_actually_free_kib']==2621440
        assert o['captured_percentage_meets_floor'] and o['captured_free_meets_floor']
        assert o['memory_sample']['host_actually_free_kib']>=2621440 and o['memory_sample']['host_memory_free_percentage']>=20
        samples.append((o['module'],o['source_sha256']))
    assert Counter(records)==Counter(samples) and len(samples)==11
    assert len(archive['helper_receipts'])==5
    for item in archive['helper_receipts']:
        h=json.loads(raw(item));assert h['actual_wait_completed'] and h['exit_code'] in [0,1]
    assert json.loads(raw(archive['helper_receipts'][-1]))['exit_code']==0
    initial=archive['root_initial_helper_terminal_report']
    assert initial['session']==94583 and initial['exit_code']==1 and initial['actual_exit_reaped'] is True
    assert set(archive['work_directories'])==set(TARGETS)
    for name,pair in targets.items():check_pairs(Path(archive['work_directories'][name]),{name:pair})
    return archive,successful[0],targets


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert not set(targets).intersection(previous)
    assert successful['environment'] == prior['audit_environment']
    files = {**prior['files'], **prior['supplemental_files']}
    assert digest(INPUTS) == '3641f744a4324342aed74d1ce2d5076593eb9cc75721e5b59f252132bcdd783b'
    additions = json.loads(INPUTS.read_text())['files']
    assert len(additions) == 28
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
            shutil.copyfile(Path(archive['work_directories'][name]) / (name + ext), OBJECTS / (name + ext))
            (OBJECTS / (name + ext)).chmod(0o444)
    stores = prior['canonical_object_stores'] + [{'directory':str(OBJECTS), 'kind':'seven fresh firstchecked targets', 'pairs':targets}]
    manifest = {
        'scope':'Retain original install_step_go reset, physical tag/name loads, pin scans, CI/VG branch kinds and selected actual callee together with physical record readback. Prove exact state preservation of actual pin_in from its recursive read-only body. Bind original iw_reset Fn0868 and derive its exact CTL[200] write, all19 constructor read frames, retained name/level stores, universe-list and expression graph observations and name decoder equality at the same selected state. Incoming graph observations and existing successful source-prefix/installer execution remain explicit; no arbitrary selected heap, decoder callback, callee-correctness callback or whole-memory reset equality. This is partial AguaL source semantics, not a total installer or native x64 correctness theorem. Remaining: prove genuine graph extensions across allocating install_header/install_value_guards/env_push, connect stored-record declaration denotation and whole install fold, construct sufficient fuel/bounds, prove compiler/ABI/ISA/native correspondence, and finish the mandatory full recursive audit.',
        'full_port_complete':False, 'audit_kind':'seven targets with exact audited dependency reuse; no new imports',
        'dependency_count':5549, 'dependencies':previous, 'prior_audited_pair_count':5549,
        'imported_module_count':0, 'imported_modules':{},
        'inherited_import_scope':'All inherited imports, dispatch and record-field proofs are already in saved5549; no inherited module is a fresh target.',
        'targets':targets, 'target_modules':TARGETS,
        'manual_target_modules':TARGETS,
        'generated_target_modules':[],
        'generated_source_directory':str(GENERATED.relative_to(ROOT)),
        'canonical_object_stores':stores, 'native_checked_object_roots':[s['directory'] for s in stores],
        'object_store_scope':'Ten disjoint stores; exact prior nine unchanged, seven new pairs copied from two firstcheck stores. No canonical single-directory claim.',
        'linux_mirror_status':'Host-retained exact objects; no Docker or host-promotion step.',
        'files':files, 'supplemental_files':{}, 'installed_library_inventory':prior['installed_library_inventory'],
        'compilation':{'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0]},
            'compiler':successful['command'][0], 'compiler_sha256':successful['compiler_sha256'],
            'environment':successful['environment'], 'attempt_archive':str(ATTEMPTS.relative_to(ROOT)),
            'attempt_archive_sha256':digest(ATTEMPTS), 'attempt_count':11, 'failed_attempts':4, 'no_launch_stops':0, 'raw_sample_count':11, 'guard_stopped_attempts':0, 'intentional_diagnostic_failures':0, 'compiled_against_prior_pairs':5549,
            'driver_helpers':{('verification/x64/compile_'+c['name'].replace('-','_')+'_native.py'):c['driver']['sha256'] for c in archive['cohorts']}, 'local_firstcheck_topology':{'trace_targets':3,'reset_graph_targets':4,'both_groups_fresh_in_this_independent_audit':True},
            'successful_targets':targets, 'inherited_imports_not_recompiled':{}},
        'recursively_rechecked_standard_roots':prior['recursively_rechecked_standard_roots'],
        'rocq_version':prior['rocq_version'], 'audit_pending':True,
        'prior_checkpoint':str(PRIOR.relative_to(ROOT)), 'prior_checkpoint_sha256':digest(PRIOR),
        'prior_saved_commit':'cf294b2de584fc415851cc1221573d1d1064b0f5',
        'final_recursive_audit_required':True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5556_METADATA_ONLY',len(files),'inputs;5549 prior+7 new targets')


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert manifest['prior_checkpoint_sha256'] == digest(PRIOR)
    assert manifest['dependencies'] == previous and manifest['targets'] == targets
    assert manifest['dependency_count'] == 5549 and manifest['imported_module_count'] == 0 and manifest['imported_modules'] == {}
    expected = prior['canonical_object_stores'] + [{'directory':str(OBJECTS),'kind':'seven fresh firstchecked targets','pairs':targets}]
    assert manifest['canonical_object_stores'] == expected
    assert manifest['native_checked_object_roots'] == [s['directory'] for s in expected]
    for store in expected:
        check_pairs(Path(store['directory']),store['pairs'])
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5556 and set(names) == set(previous) | set(targets)
    check_files(manifest['files'])
    provenance = runtime(manifest['installed_library_inventory'])
    return manifest, provenance


def configuration(manifest, provenance):
    prior = json.loads(PRIOR.read_text())
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    directories = [PRIOR_OBJECTS, IMPORT_OBJECTS, SELECTION_OBJECTS, DISPATCH_OBJECTS, CALLEE_OBJECTS, ENCLOSING_OBJECTS, FIELDS_OBJECTS, VALUE_OBJECTS, RETURN_OBJECTS, OBJECTS]
    for directory in directories:
        command += ['-R',str(directory),'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:
        command += ['-norec','ConLeche.'+name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {'status':'prepared for independent review; no checker launched','source_object_pairs':5556,
            'prior_pairs':5549,'audited_imported_pairs':0,'dependency_pairs':5549,'new_targets':TARGETS,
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
        print('X645556_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5556_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5556_METADATA_ONLY;5556 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()

if __name__ == "__main__":
    main()
