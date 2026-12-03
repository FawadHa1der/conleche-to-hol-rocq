#!/usr/bin/env python3
"""Check six concrete CI-denotation proofs. Only --audit launches a checker."""
import argparse, collections, hashlib, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
SCRIPTS=ROOT/'verification/x64'
NATIVE=ROOT.parent/'.proof-native'
OBJECTS=NATIVE/'x64-install-ci-denotation5562'
WORK=NATIVE/'x64-install-ci-denotation-work'
PRIOR=SCRIPTS/'checker-install-reset-trace-checkpoint.json'
PROVENANCE=ROOT/'verification/logs/rocq-native-toolchain-checkpoint.json'
ATTEMPTS=ROOT/'verification/logs/x64-install-ci-denotation-native-firstcheck-attempts.json'
PROPOSAL=ROOT/'verification/logs/x64-install-ci-denotation-native-audit-proposal.json'
TARGETS=['AguaLIwResetMeaning','AguaLInstallExprMask','AguaLErecGraphFrame','AguaLErecParameterWords','AguaLErecCiDenotation','AguaLInstallCiDenotation']
CATEGORIES=['Axioms:','Constants/Inductives relying on type-in-type:','Constants/Inductives relying on unsafe (co)fixpoints:','Inductives whose positivity is assumed:']
GUARDS={'rss_limit_kib':1258291,'host_actually_free_kib_floor':2097152,'host_memory_free_percentage_floor':20,'sampling_seconds':0.2,'additional_time_limit_seconds':600}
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
    assert digest(PRIOR)=='2085f16c442f8a1d75cfd22ca73ca84b283c8fb7c034d2ad5acac13772a671bf'
    prior=json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code']==0 and prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    pairs={**prior['dependencies'],**prior['targets']};assert len(pairs)==5556
    assert len(prior['canonical_object_stores'])==10
    seen=set()
    for store in prior['canonical_object_stores']:
        directory=Path(store['directory']);assert not seen.intersection(store['pairs']);seen.update(store['pairs'])
        assert {p.stem for p in directory.glob('*.vo')}==set(store['pairs'])
        assert all(pairs[n]==pair for n,pair in store['pairs'].items())
        check_pairs(directory,store['pairs'])
    assert seen==set(pairs)
    check_files({**prior['files'],**prior['supplemental_files']})
    return prior,pairs

def evidence():
    assert digest(ATTEMPTS)=='83d7d7c2ce8fb61933c9707d683a8007547eba7c11d01e3ef13fb63b53d543b2'
    a=json.loads(ATTEMPTS.read_text());check_files(a['files']);assert a['ordered_targets']==TARGETS
    directory=ROOT/a['attempt_directory'];limits={'seconds':45,'rss_kib':524288,'host_actually_free_kib':2097152,'host_memory_free_percentage':20,'sampling_seconds':0.05}
    assert a['compiler_guards']==limits
    targets={};successful=[];records=[];failures=[]
    for path in sorted(directory.glob('Agua*-attempt*.json')):
        q=json.loads(path.read_text());name=q['module'];assert name in TARGETS
        assert digest(path.with_suffix('.v'))==q['source_sha256'] and digest(path.with_suffix('.log'))==q['log_sha256']
        assert q['guards']==limits and q['resource_stop'] is None and q['monitor_error'] is None
        assert q['seconds']<=45 and q['peak_rss_kib']<=524288
        assert q['minimum_host_actually_free_kib']>=2097152 and q['minimum_host_memory_free_percentage']>=20
        records.append((name,q['source_sha256']))
        if q['exit_code']==0:
            assert name not in targets
            targets[name]={k:q[k]for k in ['source_sha256','object_sha256']};successful.append(q)
            assert digest(ROOT/'rocq'/(name+'.v'))==q['source_sha256']
        else:assert q['exit_code']==1;failures.append(q)
    assert len(records)==15 and len(failures)==9 and set(targets)==set(TARGETS)
    check_pairs(WORK,targets)
    env=successful[0]['environment'];compiler=successful[0]['compiler_sha256']
    assert all(q['environment']==env and q['compiler_sha256']==compiler for q in successful+failures)
    samples=[];stops=[]
    for path in sorted((directory/'prelaunch-observations').glob('*.json')):
        q=json.loads(path.read_text());assert q['unchanged_limits']==limits and q['required_prelaunch_actually_free_kib']==2621440
        assert q['helper_sha256']==digest(SCRIPTS/'compile_install_ci_denotation_native.py')
        if q['captured_free_meets_floor'] and q['captured_percentage_meets_floor']:
            assert q['memory_sample']['host_actually_free_kib']>=2621440
            samples.append((q['module'],q['source_sha256']))
        else:stops.append(q)
    assert collections.Counter(records)==collections.Counter(samples)
    assert len(stops)==1 and stops[0]['module']=='AguaLIwResetMeaning'
    assert stops[0]['memory_sample']['host_actually_free_kib']==2416288
    helpers=sorted(directory.glob('helper-attempt*.json'));assert len(helpers)==11
    for path in helpers:
        q=json.loads(path.read_text());assert q['actual_wait_completed'] and q['exit_code'] in [0,1]
        assert digest(path.with_suffix('.log'))==q['log_sha256']
    assert json.loads(helpers[-1].read_text())['exit_code']==0
    clean=lambda s:re.sub(r'\bProof\.(.*?)\bQed\.','Proof. <body> Qed.',s,flags=re.S)
    for name in TARGETS:
        current=(ROOT/'rocq'/(name+'.v')).read_text()
        if name=='AguaLErecGraphFrame':
            assert current.count('Import ListNotations.\n')==1;current=current.replace('Import ListNotations.\n','',1)
        assert clean(current)==clean((ROOT/a['originals'][name]).read_text()),name
        assert not re.search(r'\b(?:Admitted|admit|Axiom|Parameter|Unsafe|Unset Guard Checking|Unset Positivity Checking)\b',current)
    return a,successful[0],{n:targets[n]for n in TARGETS}

def configuration(manifest,provenance):
    command=[str(Path(provenance['prefix'])/'bin/coqchk'),'-silent','-o','-coqlib',str(NATIVE/'linux-coqlib')]
    for directory in manifest['native_checked_object_roots']:command+=['-R',directory,'ConLeche']
    command+=manifest['recursively_rechecked_standard_roots']
    for name in TARGETS:command+=['-norec','ConLeche.'+name]
    assert platform.system()=='Darwin' and platform.machine()=='arm64'
    prior=json.loads(PRIOR.read_text())
    return {'status':'prepared for independent review; no checker launched','source_object_pairs':5562,'prior_pairs':5556,
      'new_targets':TARGETS,'candidate_manifest_sha256':digest(OBJECTS/'checkpoint.json'),'module_inventory_sha256':digest(OBJECTS/'modules.json'),
      'native_checker':{'path':command[0],'sha256':digest(Path(command[0]))},'command':command,'native_environment':prior['audit_environment'],
      'guards':GUARDS,'helper_path':str(Path(__file__).relative_to(ROOT)),'helper_sha256':digest(Path(__file__)),
      'native_provenance_sha256':digest(PROVENANCE),'native_runtime_artifacts_verified':3705,'byte_identical_linux_libraries':703,
      'platform':{'system':platform.system(),'machine':platform.machine(),'macos':platform.mac_ver()[0],'rocq':'9.2.0','ocaml':'5.4.1'},'scope':manifest['scope']}

def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior,previous=prior_stores();archive,successful,targets=evidence()
    assert not set(previous).intersection(targets) and successful['environment']==prior['audit_environment']
    files={**prior['files'],**prior['supplemental_files'],**archive['files']}
    for path in [PRIOR,ATTEMPTS,Path(__file__)]:files[str(path.relative_to(ROOT))]=digest(path)
    check_files(files);provenance=runtime(prior['installed_library_inventory'])
    OBJECTS.mkdir()
    for name in TARGETS:
        for ext in ['.v','.vo']:
            shutil.copyfile(WORK/(name+ext),OBJECTS/(name+ext));(OBJECTS/(name+ext)).chmod(0o444)
    stores=prior['canonical_object_stores']+[{'directory':str(OBJECTS),'kind':'six fresh CI-denotation targets','pairs':targets}]
    manifest={'scope':'Derive declaration-word meaning across actual iw_reset, low32 expression-handle identity, CI allocator/copy/store graph preservation and copied parameter-list readback. Prove the actual erec_ci output decodes its name, universe parameters and type; retain that intermediate semantic value and original reset/tag/pin branch in actual loaded install_step_go execution. Successful incoming source execution and graph observations remain explicit. Later allocating header/value-guard calls, final installed declaration meaning, whole install fold, sufficient fuel/bounds, compiler/ABI/ISA/native correspondence and the final full recursive audit remain open. This is partial AguaL source semantics, not a native x64 endpoint.',
      'full_port_complete':False,'audit_kind':'six targets with exact audited dependency reuse; no new required imports',
      'dependency_count':5556,'dependencies':previous,'prior_audited_pair_count':5556,'imported_module_count':0,'imported_modules':{},
      'targets':targets,'target_modules':TARGETS,'manual_target_modules':TARGETS,'generated_target_modules':[],
      'canonical_object_stores':stores,'native_checked_object_roots':[s['directory']for s in stores],
      'object_store_scope':'Eleven disjoint stores; exact prior ten unchanged, six fresh pairs. No canonical single-directory claim.',
      'linux_mirror_status':'Host-retained exact objects; no Docker or host-promotion step.',
      'files':files,'supplemental_files':{},'installed_library_inventory':prior['installed_library_inventory'],
      'compilation':{'compiler':successful['command'][0],'compiler_sha256':successful['compiler_sha256'],'environment':successful['environment'],
        'attempt_archive':str(ATTEMPTS.relative_to(ROOT)),'attempt_archive_sha256':digest(ATTEMPTS),'attempt_count':15,'failed_attempts':9,
        'no_launch_stops':1,'raw_sample_count':16,'guard_stopped_attempts':0,'compiled_against_prior_pairs':5556,'successful_targets':targets,
        'notation_import_exception':archive['notation_import_exception']},
      'recursively_rechecked_standard_roots':prior['recursively_rechecked_standard_roots'],'rocq_version':prior['rocq_version'],'audit_pending':True,
      'prior_checkpoint':str(PRIOR.relative_to(ROOT)),'prior_checkpoint_sha256':digest(PRIOR),'prior_saved_commit':'440caff8862310cd4b04aea283c2eca2cf2cbf5e',
      'final_recursive_audit_required':True}
    write(OBJECTS/'checkpoint.json',manifest);write(OBJECTS/'modules.json',list(previous)+TARGETS)
    proposal=configuration(manifest,provenance);proposal['preparation_host_memory']=memory();write(PROPOSAL,proposal)
    print('PREPARED_NATIVE5562_METADATA_ONLY',len(files),'inputs;5556 prior+6 new targets')

def identities():
    manifest=json.loads((OBJECTS/'checkpoint.json').read_text());assert manifest['audit_pending'] and 'audit' not in manifest
    prior,previous=prior_stores();archive,successful,targets=evidence()
    assert manifest['dependencies']==previous and manifest['targets']==targets
    expected=prior['canonical_object_stores']+[{'directory':str(OBJECTS),'kind':'six fresh CI-denotation targets','pairs':targets}]
    assert manifest['canonical_object_stores']==expected and manifest['native_checked_object_roots']==[s['directory']for s in expected]
    for store in expected:check_pairs(Path(store['directory']),store['pairs'])
    names=json.loads((OBJECTS/'modules.json').read_text());assert len(names)==len(set(names))==5562 and set(names)==set(previous)|set(targets)
    check_files(manifest['files']);return manifest,runtime(manifest['installed_library_inventory'])

def review():
    manifest,provenance=identities();proposal=json.loads(PROPOSAL.read_text())
    assert {k:v for k,v in proposal.items()if k!='preparation_host_memory'}==configuration(manifest,provenance)
    return manifest,proposal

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
        print('X645562_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5562_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--prepare-only',action='store_true');g.add_argument('--review-only',action='store_true');g.add_argument('--audit',action='store_true')
    args=parser.parse_args()
    if args.prepare_only:prepare()
    elif args.review_only:review();print('REVIEWED_NATIVE5562_METADATA_ONLY; no checker launched')
    else:audit()
