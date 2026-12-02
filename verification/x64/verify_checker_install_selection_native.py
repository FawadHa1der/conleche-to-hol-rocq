#!/usr/bin/env python3
"""Audit one physical source-selection proof with three disjoint object stores.
Only --audit launches the independent kernel. There are no Docker actions.
"""
import argparse, hashlib, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
SCRIPTS = ROOT / 'verification/x64'
NATIVE = ROOT.parent / '.proof-native'
OBJECTS = NATIVE / 'x64-install-selection5498'
WORK = NATIVE / 'x64-install-selection-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
PRIOR = SCRIPTS / 'checker-install-pins-checkpoint.json'
IMPORTS = ROOT / 'verification/logs/x64-install-selection-main4418-import-proposal.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
PROPOSAL = ROOT / 'verification/logs/x64-install-selection-native-audit-proposal.json'
ATTEMPTS = ROOT / 'verification/logs/x64-install-selection-native-firstcheck-attempts.json'
TARGETS = ['AguaLInstallSourceSelection']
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

def import_pairs(previous):
    assert digest(IMPORTS) == '2bdd85eed081de1109f59843c08dcb4d5bd100a049c50b68ef2a4eb988ef51ca'
    imported = json.loads(IMPORTS.read_text())
    assert digest(ROOT / 'verification/logs/x64-install-selection-main4418-root-import-review.json') == digest(IMPORTS)
    provider_path = ROOT / imported['provider_checkpoint']
    assert digest(provider_path) == imported['provider_checkpoint_sha256']
    provider = json.loads(provider_path.read_text())
    recursive = imported['fully_recursive_provenance']
    recursive_path = ROOT / recursive['checkpoint']
    assert digest(recursive_path) == recursive['checkpoint_sha256']
    full = json.loads(recursive_path.read_text())
    assert full['module_count'] == 3070 and full['assumption_categories'] == 'all four empty'
    assert digest(ROOT / full['kernel_log']) == full['kernel_log_sha256'] == recursive['kernel_log_sha256']
    log = (ROOT / full['kernel_log']).read_text()
    assert all(re.search(re.escape(c) + r'\s*<none>', log) for c in CATEGORIES)
    pairs = imported['new_imported_modules']
    assert len(pairs) == 120 and not set(pairs).intersection(previous)
    assert len(imported['existing_prior_overlap']) == 76
    for name, pair in {**pairs, **imported['existing_prior_overlap']}.items():
        assert pair == provider['objects'][name] == full['objects'][name]
        assert digest(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
        if name in previous:
            assert all(pair[k] == previous[name][k] for k in ['source_sha256', 'object_sha256'])
    assert set(imported['direct_imports']) == set(pairs) | set(imported['existing_prior_overlap'])
    assert all(set(v) <= set(imported['direct_imports']) for v in imported['direct_imports'].values())
    check_pairs(IMPORT_OBJECTS, pairs)
    assert {p.name for p in IMPORT_OBJECTS.iterdir()} == {n + ext for n in pairs for ext in ['.v', '.vo']}
    return imported, pairs


def evidence():
    archive = json.loads(ATTEMPTS.read_text())
    assert (archive['attempt_count'], archive['failed_attempts'], archive['prelaunch_stops']) == (1, 0, 0)
    assert len(archive['attempts']) == 1
    a = archive['attempts'][0]
    r = a['receipt']
    assert json.loads(a['receipt_raw_text']) == r
    assert hashlib.sha256(a['receipt_raw_text'].encode()).hexdigest() == a['receipt_sha256']
    for kind in ['source', 'log']:
        assert hashlib.sha256(a[kind + '_text'].encode()).hexdigest() == a[kind + '_sha256'] == r[kind + '_sha256']
    assert hashlib.sha256(a['prelaunch_sample_raw_text'].encode()).hexdigest() == a['prelaunch_sample_sha256']
    observation = json.loads(a['prelaunch_sample_raw_text'])
    assert observation['captured_free_meets_floor'] and observation['captured_percentage_meets_floor']
    assert observation['module'] == r['module'] == TARGETS[0]
    assert observation['source_sha256'] == r['source_sha256']
    assert observation['helper_sha256'] == archive['driver_helper_sha256'] == digest(ROOT / archive['driver_helper'])
    assert r['exit_code'] == 0 and r['resource_stop'] is None and r['monitor_error'] is None
    assert r['guards'] == {'seconds':45, 'rss_kib':1258291, 'host_actually_free_kib':2097152,
                           'host_memory_free_percentage':20, 'sampling_seconds':0.05}
    assert observation['unchanged_limits'] == r['guards'] and observation['required_prelaunch_actually_free_kib'] == 3355443
    assert r['source_sha256'] == '5421112af0ed61f4785be43c157353f0c214c22165acde1cc311e4d223747d94'
    assert r['object_sha256'] == '9a53de31bf1734d35a8ef7b7c6d161d2736d94a917391ec5d77a83dd0c4406c7'
    targets = {r['module']: {k:r[k] for k in ['source_sha256', 'object_sha256']}}
    check_pairs(WORK, targets)
    assert digest(ROOT / 'rocq' / (r['module'] + '.v')) == r['source_sha256']
    return archive, r, targets


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    assert digest(PRIOR) == 'ac7c5aab328fb31d255bdf4d890ba5d28855af539fb7e1154302c6a7dffa2c16'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty'] and prior['audit']['resource_stop'] is None
    assert prior['audit']['monitor_error'] is None and prior['canonical_object_root'] == str(PRIOR_OBJECTS)
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5377
    check_pairs(PRIOR_OBJECTS, previous)
    imported, pairs = import_pairs(previous)
    archive, successful, targets = evidence()
    assert not (set(targets) & (set(previous) | set(pairs)))
    files = {**prior['files'], **prior['supplemental_files']}
    check_files(files)
    provenance = runtime(prior['installed_library_inventory'])
    additions = [PRIOR, IMPORTS, ATTEMPTS, Path(__file__), ROOT / 'rocq/AguaLInstallSourceSelection.v',
                 ROOT / imported['provider_checkpoint'], ROOT / imported['fully_recursive_provenance']['checkpoint'],
                 ROOT / imported['fully_recursive_provenance']['kernel_log']]
    additions += list((ROOT / 'verification/logs').glob('x64-install-selection-*'))
    additions += [SCRIPTS / name for name in ['compile_install_selection_native.py',
                  'review_install_selection_imports.py', 'review_install_selection_firstcheck.py']]
    additions += [ROOT / 'rocq' / (name + '.v') for name in pairs]
    for path in additions:
        if path == PROPOSAL:
            continue
        key = str(path.relative_to(ROOT)); value = digest(path)
        assert key not in files or files[key] == value, key
        files[key] = value
    OBJECTS.mkdir()
    for name in TARGETS:
        for ext in ['.v', '.vo']:
            shutil.copyfile(WORK / (name + ext), OBJECTS / (name + ext))
            (OBJECTS / (name + ext)).chmod(0o444)
    stores = [
        {'directory':str(PRIOR_OBJECTS), 'kind':'saved5377', 'pairs':previous},
        {'directory':str(IMPORT_OBJECTS), 'kind':'120 prior-audited imports', 'pairs':pairs},
        {'directory':str(OBJECTS), 'kind':'one fresh firstchecked target', 'pairs':targets}]
    manifest = {
        'scope':'One fresh source-selection module. Actual physical tag/name interpretation and successful original pin_in scans derive the definition/opaque membership branch and exact SourceValueInstall guard Result; theorem selection retains the header guard and deferred TheoremValue group. Ordinary row meaning excludes basis and inductive representations. All row/name/read-frame and actual successful execution premises remain explicit. Full install_step_go dispatch/callee correctness, enclosing bounds/ownership/fold, actual compiler/ABI/ISA/native artifact and final full recursive audit remain open.',
        'full_port_complete':False, 'audit_kind':'one target with exact audited dependency reuse and explicit inherited imports',
        'dependency_count':5497, 'dependencies':{**previous, **pairs}, 'prior_audited_pair_count':5377,
        'imported_module_count':120, 'imported_modules':pairs, 'import_provenance':imported,
        'targets':targets, 'target_modules':TARGETS, 'manual_target_modules':TARGETS, 'generated_target_modules':[],
        'canonical_object_stores':stores, 'native_checked_object_roots':[s['directory'] for s in stores],
        'object_store_scope':'Three disjoint stores. No canonical single-directory claim; no inherited objects recopied.',
        'linux_mirror_status':'No Docker or host-promotion step is required; all exact objects are host retained.',
        'files':files, 'supplemental_files':{}, 'installed_library_inventory':prior['installed_library_inventory'],
        'compilation':{'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0]},
            'compiler':successful['command'][0], 'compiler_sha256':successful['compiler_sha256'],
            'environment':successful['environment'], 'attempt_archive':str(ATTEMPTS.relative_to(ROOT)),
            'attempt_archive_sha256':digest(ATTEMPTS), 'attempt_count':1, 'failed_attempts':0,
            'driver_helpers':{archive['driver_helper']:archive['driver_helper_sha256']},
            'successful_targets':targets, 'inherited_imports_not_recompiled':pairs},
        'recursively_rechecked_standard_roots':prior['recursively_rechecked_standard_roots'],
        'rocq_version':prior['rocq_version'], 'audit_pending':True,
        'prior_checkpoint':str(PRIOR.relative_to(ROOT)), 'prior_checkpoint_sha256':digest(PRIOR),
        'prior_saved_commit':'8fdb70eed6fa6adc27e51eb85f2712af94919f1c',
        'final_recursive_audit_required':True}
    write(OBJECTS / 'checkpoint.json', manifest)
    write(OBJECTS / 'modules.json', list(previous) + list(pairs) + TARGETS)
    proposal = configuration(manifest, provenance)
    proposal['preparation_host_memory'] = memory()
    write(PROPOSAL, proposal)
    print('PREPARED_NATIVE5498_METADATA_ONLY', len(files), 'inputs;5377 prior+120 audited imports+1 fresh target')


def identities():
    manifest = json.loads((OBJECTS / 'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert digest(PRIOR) == manifest['prior_checkpoint_sha256'] == 'ac7c5aab328fb31d255bdf4d890ba5d28855af539fb7e1154302c6a7dffa2c16'
    prior = json.loads(PRIOR.read_text()); previous = {**prior['dependencies'], **prior['targets']}
    imported, pairs = import_pairs(previous)
    archive, successful, targets = evidence()
    assert len(previous) == 5377 and len(pairs) == 120 and list(targets) == TARGETS
    assert manifest['dependencies'] == {**previous, **pairs} and manifest['targets'] == targets
    assert manifest['imported_modules'] == pairs and manifest['import_provenance'] == imported
    expected = [ {'directory':str(PRIOR_OBJECTS),'kind':'saved5377','pairs':previous},
                 {'directory':str(IMPORT_OBJECTS),'kind':'120 prior-audited imports','pairs':pairs},
                 {'directory':str(OBJECTS),'kind':'one fresh firstchecked target','pairs':targets}]
    assert manifest['canonical_object_stores'] == expected
    for store in expected:
        check_pairs(Path(store['directory']), store['pairs'])
    names = json.loads((OBJECTS / 'modules.json').read_text())
    assert len(names) == len(set(names)) == 5498 and set(names) == set(previous) | set(pairs) | set(targets)
    check_files(manifest['files'])
    provenance = runtime(manifest['installed_library_inventory'])
    return manifest, provenance


def configuration(manifest, provenance):
    prior = json.loads(PRIOR.read_text())
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    for directory in [PRIOR_OBJECTS, IMPORT_OBJECTS, OBJECTS]:
        command += ['-R', str(directory), 'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:
        command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return {'status':'prepared for independent review; no checker launched','source_object_pairs':5498,
            'prior_pairs':5377,'audited_imported_pairs':120,'dependency_pairs':5497,'new_targets':TARGETS,
            'frozen_input_count':len(manifest['files']), 'candidate_manifest_sha256':digest(OBJECTS / 'checkpoint.json'),
            'module_inventory_sha256':digest(OBJECTS / 'modules.json'),
            'native_object_directories':[str(PRIOR_OBJECTS),str(IMPORT_OBJECTS),str(OBJECTS)],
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
        print('X645498_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5498_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        print('REVIEWED_NATIVE5498_METADATA_ONLY;5498 exact pairs/703 libraries/3705 runtime artifacts; no checker launched')
    else:
        audit()

if __name__ == "__main__":
    main()
