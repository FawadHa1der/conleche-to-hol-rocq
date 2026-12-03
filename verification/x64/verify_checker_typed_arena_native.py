#!/usr/bin/env python3
"""Check all eight new concrete-arena/singleton targets over the accepted5589 boundary."""
import argparse, ast, collections, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT.parent / '.proof-native'
PARENT = ROOT / 'verification/x64/verify_checker_typed_list_native.py'
assert hashlib.sha256(PARENT.read_bytes()).hexdigest() == 'd0da981219101b33acb65f48d497247ec10675e71ddc3e7a51706ac1c88a3fc5'
spec = importlib.util.spec_from_file_location('list_parent', PARENT)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
base, digest, memory, write = parent.base, parent.digest, parent.memory, parent.write
GUARDS, CATEGORIES = parent.GUARDS, parent.CATEGORIES
PRIOR = ROOT / 'verification/x64/checker-typed-list-checkpoint.json'
POLICY = ROOT / 'verification/logs/x64-typed-arena-small-kernel-policy-review.json'
PROPOSAL = ROOT / 'verification/logs/x64-typed-arena-native-audit-proposal.json'
OBJECTS = NATIVE / 'x64-typed-arena5597'
GROUPS = [('x64-str-ls1-typed-source-native-firstcheck-attempts.json', '99ef0ddd4a72b842fae5b5fca5cd00c56f43349550e99c5592529a348d5b9eb7', 'x64-str-ls1-typed-source-work', ['AguaLStrLs1TypedMetadata', 'AguaLStrLs1TypedOperation'], 1, 0), ('x64-typed-arena-state-native-firstcheck-attempts.json', '50eb12cb710e721a252285b21a214916515df07c97241856cbdf6e2ac677699b', 'x64-typed-arena-state-work', ['AguaLArenaTypedNameLevelStore', 'AguaLArenaTypedLsStore', 'AguaLArenaTypedCoreState', 'AguaLArenaTypedExprStore', 'AguaLArenaTypedState', 'AguaLStrLs1ArenaOperation'], 9, 0)]
TARGETS = [name for _,_,_,names,_,_ in GROUPS for name in names]
LIMITS = dict(seconds=45, rss_kib=393216, host_actually_free_kib=1048576,
              host_memory_free_percentage=50, sampling_seconds=0.05)
SCOPE = ('Concrete full-field name/level/list/expression store and cache/memo/pin/AState records. '
         'Actual str_ls1 agrees with the concrete internLsNode result and seven-field LsStep, '
         'using the real LsStore.derOfView recurrence with a quantified mixHash interpretation '
         'and an explicit child-level metadata invariant. Successful existing list views are '
         'preserved without a well-formedness premise. Full CoreS, nested name/level denotation, '
         'stored hit-metadata invariants, primitive runtime realization, compiler/ABI/ISA native '
         'endpoint, allocating guards/install/fold, HOL/Main closure and final recursive audits '
         'remain open; full_port_complete stays false.')


def clean(text):
    return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)


def frozen_source(name):
    group = 'x64-str-ls1-typed-source-originals' if name in GROUPS[0][3] else 'x64-typed-arena-state-originals'
    original = ROOT / 'verification/logs' / group / (name + '.v')
    assert clean(original.read_text()) == clean((ROOT / 'rocq' / (name + '.v')).read_text()), name


def evidence():
    assert digest(PRIOR) == '6713ccd74ffe1ed05bf2008bf0ea4bc7f1d2025ae0d9e334c6609c37bb811536'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and not prior['full_port_complete']
    audit = prior['audit']
    assert audit['exit_code'] == 0 and audit['resource_stop'] is None and audit['monitor_error'] is None
    assert audit['all_four_assumption_categories_empty']
    assert digest(Path(audit['kernel_log'])) == audit['kernel_log_sha256']
    raw = Path(audit['kernel_log']).read_text()
    assert all(re.search(re.escape(label) + r'\s*<none>', raw) for label in CATEGORIES)
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5589 and set(previous).isdisjoint(TARGETS)
    assert len(prior['canonical_object_stores']) == 14
    seen = set()
    for store in prior['canonical_object_stores']:
        assert seen.isdisjoint(store['pairs'])
        seen.update(store['pairs'])
        assert {name: previous[name] for name in store['pairs']} == store['pairs']
        directory = Path(store['directory'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        base.check_pairs(directory, store['pairs'])
    assert seen == set(previous)
    base.check_files({**prior['files'], **prior['supplemental_files']})
    provenance = base.runtime(prior['installed_library_inventory'])
    compiler = Path(provenance['prefix']) / 'bin/coqc'
    targets, archives, work = {}, [], {}
    for filename, expected, directory, names, failures, stops in GROUPS:
        path = ROOT / 'verification/logs' / filename
        assert digest(path) == expected
        archive = json.loads(path.read_text())
        base.check_files(archive['files'])
        assert archive['ordered_targets'] == names
        attempts = ROOT / archive['attempt_directory']
        succeeded, tried, failed = {}, [], 0
        for record in sorted(attempts.glob('*-attempt*.json')):
            q = json.loads(record.read_text())
            name = q['module']; assert name in names and q['guards'] == LIMITS
            assert digest(record.with_suffix('.v')) == q['source_sha256']
            assert digest(record.with_suffix('.log')) == q['log_sha256']
            assert q['compiler_sha256'] == digest(compiler)
            assert q['environment'] == prior['compilation']['environment']
            assert q['resource_stop'] is None and q['monitor_error'] is None
            assert q['seconds'] <= LIMITS['seconds'] and q['peak_rss_kib'] <= LIMITS['rss_kib']
            assert q['minimum_host_actually_free_kib'] >= LIMITS['host_actually_free_kib']
            assert q['minimum_host_memory_free_percentage'] >= LIMITS['host_memory_free_percentage']
            tried.append((name, q['source_sha256']))
            if q['exit_code'] == 0:
                assert name not in succeeded
                assert 'Closed under the global context' in record.with_suffix('.log').read_text()
                succeeded[name] = {k:q[k] for k in ['source_sha256','object_sha256']}
            else:
                assert q['exit_code'] == 1
                failed += 1
        good, stopped = [], 0
        for path in sorted((attempts / 'prelaunch-observations').glob('*.json')):
            q = json.loads(path.read_text())
            assert q['unchanged_limits'] == LIMITS
            assert digest(Path(q['helper_path'])) == q['helper_sha256']
            assert q['required_prelaunch_actually_free_kib'] == LIMITS['rss_kib'] + LIMITS['host_actually_free_kib']
            mem = q['memory_sample']
            admits = mem['host_actually_free_kib'] >= q['required_prelaunch_actually_free_kib'] and mem['host_memory_free_percentage'] >= LIMITS['host_memory_free_percentage']
            assert admits == (q['captured_free_meets_floor'] and q['captured_percentage_meets_floor'])
            if admits: good.append((q['module'],q['source_sha256']))
            else: stopped += 1
        assert collections.Counter(good) == collections.Counter(tried)
        assert failed == failures and stopped == stops and set(succeeded) == set(names)
        assert len(tried) == len(names) + failures
        directory = NATIVE / directory
        assert {p.stem for p in directory.glob('*.vo')} == set(names)
        base.check_pairs(directory, succeeded)
        for name, pair in succeeded.items():
            frozen_source(name)
            assert digest(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
            assert pair == {k:archive['successful_targets'][name][k] for k in pair}
            targets[name] = pair; work[name] = directory
        archives.append((ROOT / 'verification/logs' / filename, archive))
    assert set(targets) == set(TARGETS) and len(TARGETS) == 8
    assert digest(POLICY) == 'e126501f7714a3cb7630e4a3ab143ba5d38897c967e9d3719251e9441a350fe4'
    policy = json.loads(POLICY.read_text())
    assert policy['guards'] == GUARDS and policy['actual_free_admission_kib'] == 1835008
    return prior, previous, targets, archives, work, provenance


def configuration(manifest, provenance):
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    for directory in manifest['native_checked_object_roots']:
        command += ['-R', directory, 'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS: command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return dict(status='prepared for independent review; no checker launched', source_object_pairs=5597,
        prior_pairs=5589, new_targets=TARGETS, candidate_manifest_sha256=digest(OBJECTS/'checkpoint.json'),
        module_inventory_sha256=digest(OBJECTS/'modules.json'), native_checker=dict(path=command[0],sha256=digest(Path(command[0]))),
        command=command, native_environment=manifest['compilation']['environment'], guards=GUARDS,
        helper_path=str(Path(__file__).relative_to(ROOT)), helper_sha256=digest(Path(__file__)),
        native_provenance_sha256=digest(base.PROVENANCE), native_runtime_artifacts_verified=3705,
        byte_identical_linux_libraries=703, platform=dict(system=platform.system(),machine=platform.machine(),macos=platform.mac_ver()[0],rocq='9.2.0',ocaml='5.4.1'),scope=SCOPE)


def prepare():
    assert not OBJECTS.exists() and not PROPOSAL.exists()
    prior, previous, targets, archives, work, provenance = evidence()
    files = {**prior['files'],**prior['supplemental_files']}
    for path, archive in archives:
        files.update(archive['files']);files[str(path.relative_to(ROOT))] = digest(path)
    for path in [PRIOR,PARENT,POLICY,Path(__file__)]:files[str(path.relative_to(ROOT))] = digest(path)
    base.check_files(files)
    OBJECTS.mkdir()
    for name in TARGETS:
        for suffix in ['.v','.vo']:
            dest = OBJECTS/(name+suffix);shutil.copyfile(work[name]/dest.name,dest);dest.chmod(0o444)
    canonical = prior['canonical_object_stores'] + [dict(directory=str(OBJECTS),kind='eight fresh concrete-arena and typed-singleton source targets',pairs=targets)]
    manifest = dict(scope=SCOPE, full_port_complete=False, audit_pending=True,
        audit_kind='eight fresh targets with exact accepted5589 dependency reuse; no additional imports',
        dependency_count=5589, dependencies=previous, prior_audited_pair_count=5589,
        imported_module_count=0, imported_modules={},targets=targets,target_modules=TARGETS,
        manual_target_modules=TARGETS,generated_target_modules=[],canonical_object_stores=canonical,
        native_checked_object_roots=[s['directory'] for s in canonical],object_store_scope='Fifteen disjoint stores; all eight fresh targets explicitly kernel checked.',
        files=files,supplemental_files={},installed_library_inventory=prior['installed_library_inventory'],
        compilation=dict(compiler=prior['compilation']['compiler'],compiler_sha256=prior['compilation']['compiler_sha256'],
            environment=prior['compilation']['environment'],successful_targets=targets,attempt_archives={str(p.relative_to(ROOT)):digest(p) for p,_ in archives}),
        recursively_rechecked_standard_roots=prior['recursively_rechecked_standard_roots'],rocq_version=prior['rocq_version'],
        prior_checkpoint=str(PRIOR.relative_to(ROOT)),prior_checkpoint_sha256=digest(PRIOR),
        kernel_policy_review=str(POLICY.relative_to(ROOT)),kernel_policy_review_sha256=digest(POLICY),final_recursive_audit_required=True)
    write(OBJECTS/'checkpoint.json',manifest);write(OBJECTS/'modules.json',list(previous)+TARGETS)
    proposal=configuration(manifest,provenance);proposal['preparation_host_memory']=memory();write(PROPOSAL,proposal)
    print('PREPARED_NATIVE5597_METADATA_ONLY; no checker launched')


def review():
    prior, previous, targets, archives, work, provenance = evidence()
    manifest=json.loads((OBJECTS/'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert manifest['dependencies']==previous and manifest['targets']==targets
    expected=prior['canonical_object_stores']+[dict(directory=str(OBJECTS),kind='eight fresh concrete-arena and typed-singleton source targets',pairs=targets)]
    assert manifest['canonical_object_stores']==expected
    assert manifest['native_checked_object_roots']==[s['directory'] for s in expected]
    assert {p.stem for p in OBJECTS.glob('*.vo')}==set(TARGETS)
    base.check_pairs(OBJECTS,targets);base.check_files(manifest['files'])
    names=json.loads((OBJECTS/'modules.json').read_text())
    assert len(names)==len(set(names))==5597 and set(names)==set(previous)|set(targets)
    proposal=json.loads(PROPOSAL.read_text())
    assert {k:v for k,v in proposal.items() if k!='preparation_host_memory'}==configuration(manifest,provenance)
    return manifest,proposal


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
        print('X645597_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5597_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
    if not success:
        raise SystemExit(1)

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--prepare-only',action='store_true')
    group.add_argument('--review-only',action='store_true')
    group.add_argument('--audit',action='store_true')
    args=parser.parse_args()
    if args.prepare_only:prepare()
    elif args.review_only:
        review();print('REVIEWED_NATIVE5597_METADATA_ONLY; no checker launched')
    else:audit()
