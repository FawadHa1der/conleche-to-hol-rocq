#!/usr/bin/env python3
"""Audit eight physical record-return proofs with nine disjoint object stores.
Only --audit launches the independent kernel. There are no Docker actions.
"""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
OBJECTS = NATIVE / 'x64-install-return-records5549'
WORK = NATIVE / 'x64-install-return-records-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
SELECTION_OBJECTS = NATIVE / 'x64-install-selection5498'
DISPATCH_OBJECTS = NATIVE / 'x64-install-selected-calls5506'
CALLEE_OBJECTS = NATIVE / 'x64-erec-callees5514'
ENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'
FIELDS_OBJECTS = NATIVE / 'x64-erec-record-fields5530'
VALUE_OBJECTS = NATIVE / 'x64-install-value-protection5541'
PRIOR = SCRIPTS / 'checker-install-value-protection-checkpoint.json'
GENERATED = SCRIPTS / 'generated/install-return-records'
INPUTS = ROOT / 'verification/logs/x64-install-return-records-audit-input-map-v2.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-return-records-native-audit-original-cap-proposal.json'
ATTEMPTS = ROOT / 'verification/logs/x64-install-return-records-native-firstcheck-attempts.json'
TARGETS = ['AguaLErecStoredFields', 'AguaLErecCiPool', 'AguaLErecCiReadback', 'AguaLErecVgRecordReadback', 'AguaLInstallValueRecordReadback', 'AguaLConcreteInstallValueRecords', 'AguaLInstallDispatchRecords', 'AguaLInstallStepGoRecords']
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
    assert digest(PRIOR) == '12c337189450c6f3dad0a1cb21db864188f9a9fda2e07d69540d0c7d7896e75b'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5541 and len(prior['canonical_object_stores']) == 8
    expected_roots = [str(PRIOR_OBJECTS), str(IMPORT_OBJECTS), str(SELECTION_OBJECTS), str(DISPATCH_OBJECTS), str(CALLEE_OBJECTS), str(ENCLOSING_OBJECTS), str(FIELDS_OBJECTS), str(VALUE_OBJECTS)]
    assert prior['native_checked_object_roots'] == expected_roots
    seen = set()
    for store, directory, count in zip(prior['canonical_object_stores'], expected_roots, [5377,120,1,8,8,8,8,11]):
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
    assert digest(ATTEMPTS) == '3414622d21cf787bc20b6637398e17c5869e6a3ed58cc34515e84c5e6580a3c1'
    assert (archive['attempt_count'],archive['successful_target_count'],archive['ordinary_failures']) == (12,8,4)
    assert (archive['resource_or_monitor_stops'],archive['raw_sample_count'],archive['no_launch_samples']) == (0,13,1)
    assert archive['pending_targets'] == []
    def raw(value):
        assert hashlib.sha256(value['raw_text'].encode()).hexdigest()==value['sha256']
        return value['raw_text']
    for key in ['source_plan','driver','tighter_driver','original_proposal','tighter_proposal']:raw(archive[key])
    assert archive['driver']['sha256']==digest(SCRIPTS/'compile_install_return_records_native.py')=='1434bce4a6126a1675d77186dccbff2e55953557e5763d1939ff6da6aeb6661e'
    assert archive['tighter_driver']['sha256']==digest(SCRIPTS/'compile_install_return_records_native_512m.py')=='8d1325d15432f0aea4f94a094e25fafd19969f40429926bec7cfef3f19e6aeb4'
    assert archive['driver']['raw_text'].replace("'rss_kib': 1258291","'rss_kib': 524288")==archive['tighter_driver']['raw_text']
    original=json.loads(raw(archive['original_proposal']))
    assert original['prior_pairs']==5541 and original['additional_imports']==0
    old_limits={'seconds':45,'rss_kib':1258291,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
    new_limits=dict(old_limits,rss_kib=524288)
    profiles={archive['driver']['sha256']:old_limits,archive['tighter_driver']['sha256']:new_limits}
    targets,successful,records,samples,failures={ },[],[],[],[]
    for attempt in archive['attempts']:
        r=json.loads(raw(attempt['receipt']));raw(attempt['source']);raw(attempt['log'])
        assert attempt['module']==r['module'] and r['module'] in TARGETS
        assert attempt['source']['sha256']==r['source_sha256'] and attempt['log']['sha256']==r['log_sha256']
        assert r['guards'] in [old_limits,new_limits] and r['monitor_error'] is None and r['resource_stop'] is None
        assert r['environment']==original['environment']
        assert r['seconds']<=45 and r['peak_rss_kib']<=r['guards']['rss_kib']
        assert r['minimum_host_actually_free_kib']>=2097152 and r['minimum_host_memory_free_percentage']>=20
        records.append((r['module'],r['source_sha256'],r['guards']['rss_kib']))
        if r['exit_code']!=0:
            assert r['exit_code']==1
            failures.append(r['module'])
        else:
            assert r['module'] not in targets
            targets[r['module']]={k:r[k] for k in ['source_sha256','object_sha256']};successful.append(r)
            assert archive['successful_targets'][r['module']]['receipt_sha256']==attempt['receipt']['sha256']
            assert digest(ROOT/'rocq'/(r['module']+'.v'))==r['source_sha256']
    assert failures==['AguaLErecStoredFields','AguaLErecStoredFields','AguaLInstallDispatchRecords','AguaLInstallStepGoRecords']
    assert list(targets)==TARGETS
    assert sum(r[2]==1258291 for r in records)==9 and sum(r[2]==524288 for r in records)==3
    assert all(r['environment']==successful[0]['environment'] and r['compiler_sha256']==successful[0]['compiler_sha256'] for r in successful)
    rejected=[]
    for item in archive['observations']:
        o=json.loads(raw(item));limits=profiles[o['helper_sha256']]
        assert o['unchanged_limits']==limits and o['required_prelaunch_actually_free_kib']==limits['rss_kib']+2097152
        assert o['captured_percentage_meets_floor']
        if o['captured_free_meets_floor']:samples.append((o['module'],o['source_sha256'],limits['rss_kib']))
        else:rejected.append(item)
    assert Counter(records)==Counter(samples) and len(samples)==12 and len(rejected)==1
    stop=json.loads(raw(archive['no_launch_stop']));raw(archive['prelaunch_only_source'])
    assert archive['no_launch_stop']['sha256']=='5661d5b474e1b4db89e3d57602125d687eda481ecf0d8b79022a5cec74dc8178'
    assert stop['observation_sha256']==rejected[0]['sha256'] and stop['source_sha256']==archive['prelaunch_only_source']['sha256']
    assert stop['automatic_retry'] is False and stop['helper_pid_absence']['exit']==1 and stop['helper_pid_absence']['stdout']==''
    assert len(archive['helper_receipts'])==6
    for item in archive['helper_receipts']:
        h=json.loads(raw(item));assert h['actual_wait_completed'] and h['exit_code'] in [0,1]
    assert json.loads(raw(archive['helper_receipts'][-1]))['exit_code']==0
    check_pairs(WORK,targets)
    return archive,successful[0],targets


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert not set(targets).intersection(previous)
    assert successful['environment'] == prior['audit_environment']
    files = {**prior['files'], **prior['supplemental_files']}
    assert digest(INPUTS) == '9becbaa03f443771dd20f92b3ce57423ae703f36f19c34ac6ea3e06cee8eb7be'
    additions = json.loads(INPUTS.read_text())['files']
    assert len(additions) == 32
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
        'scope':'Read exact eight-field CI and six-field VG records after successful actual installer execution. Derive room and no-wrap facts from actual allocation and checked initialized capacity. Execute the actual dispatch and pin boolean, expose either immediate check_decl return or actual install_value call with its resulting physical record vectors, and connect the result to a successful actual install_step_go invocation. No new call binding, nested success, callee correctness, Owned, PoolSmall or decoder equality is supplied at the final loaded entry. This remains partial AguaL source execution and physical readback, not record denotation. Remaining: Relate each selected callee memory and copied record field to source constant/declaration denotation through proved name/level/list/expression graph extensions, not an unchanged-decoder assumption. Integrate actual install_step and the whole installation fold; construct sufficient fuel and bounds for total successful execution. Prove complete compiler/ABI/ISA/native artifact correspondence and final full recursive audit. The current ReturnRecords existential does not retain its selected start/kinds relation to the original entry; a separate actual reset/pin/tag trace bridge is required before source denotation, and remains outside this cohort.',
        'full_port_complete':False, 'audit_kind':'eight targets with exact audited dependency reuse; no new imports',
        'dependency_count':5541, 'dependencies':previous, 'prior_audited_pair_count':5541,
        'imported_module_count':0, 'imported_modules':{},
        'inherited_import_scope':'All inherited imports, dispatch and record-field proofs are already in saved5541; no inherited module is a fresh target.',
        'targets':targets, 'target_modules':TARGETS,
        'manual_target_modules':[n for n in TARGETS if not n.startswith('AguaChecker')],
        'generated_target_modules':[],
        'generated_source_directory':str(GENERATED.relative_to(ROOT)),
        'canonical_object_stores':stores, 'native_checked_object_roots':[s['directory'] for s in stores],
        'object_store_scope':'Nine disjoint stores; exact prior eight unchanged, only eight new pairs copied. No canonical single-directory claim.',
        'linux_mirror_status':'Host-retained exact objects; no Docker or host-promotion step.',
        'files':files, 'supplemental_files':{}, 'installed_library_inventory':prior['installed_library_inventory'],
        'compilation':{'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0]},
            'compiler':successful['command'][0], 'compiler_sha256':successful['compiler_sha256'],
            'environment':successful['environment'], 'attempt_archive':str(ATTEMPTS.relative_to(ROOT)),
            'attempt_archive_sha256':digest(ATTEMPTS), 'attempt_count':12, 'failed_attempts':4, 'no_launch_stops':1, 'raw_sample_count':13, 'guard_stopped_attempts':0, 'intentional_diagnostic_failures':0, 'compiled_against_prior_pairs':5541,
            'driver_helpers':{'verification/x64/compile_install_return_records_native.py':archive['driver']['sha256'], 'verification/x64/compile_install_return_records_native_512m.py':archive['tighter_driver']['sha256']},
            'successful_targets':targets, 'inherited_imports_not_recompiled':{}},
        'recursively_rechecked_standard_roots':prior['recursively_rechecked_standard_roots'],
        'rocq_version':prior['rocq_version'], 'audit_pending':True,
        'prior_checkpoint':str(PRIOR.relative_to(ROOT)), 'prior_checkpoint_sha256':digest(PRIOR),
        'prior_saved_commit':'ea5dfb88423ae10c9ae16079e5a98c4616e78236',
        'final_recursive_audit_required':True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5549_METADATA_ONLY',len(files),'inputs;5541 prior+8 new targets')


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    prior, previous = prior_stores()
    archive, successful, targets = evidence()
    assert manifest['prior_checkpoint_sha256'] == digest(PRIOR)
    assert manifest['dependencies'] == previous and manifest['targets'] == targets
    assert manifest['dependency_count'] == 5541 and manifest['imported_module_count'] == 0 and manifest['imported_modules'] == {}
    expected = prior['canonical_object_stores'] + [{'directory':str(OBJECTS),'kind':'eight fresh firstchecked targets','pairs':targets}]
    assert manifest['canonical_object_stores'] == expected
    assert manifest['native_checked_object_roots'] == [s['directory'] for s in expected]
    for store in expected:
        check_pairs(Path(store['directory']),store['pairs'])
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5549 and set(names) == set(previous) | set(targets)
    check_files(manifest['files'])
    provenance = runtime(manifest['installed_library_inventory'])
    return manifest, provenance


def configuration(manifest, provenance):
    prior = json.loads(PRIOR.read_text())
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    directories = [PRIOR_OBJECTS, IMPORT_OBJECTS, SELECTION_OBJECTS, DISPATCH_OBJECTS, CALLEE_OBJECTS, ENCLOSING_OBJECTS, FIELDS_OBJECTS, VALUE_OBJECTS, OBJECTS]
    for directory in directories:
        command += ['-R',str(directory),'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:
        command += ['-norec','ConLeche.'+name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {'status':'prepared for independent review; no checker launched','source_object_pairs':5549,
            'prior_pairs':5541,'audited_imported_pairs':0,'dependency_pairs':5541,'new_targets':TARGETS,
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
        print('X645549_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5549_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5549_METADATA_ONLY;5549 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()

if __name__ == "__main__":
    main()
