#!/usr/bin/env python3
"""Check thirteen exact Main imports and one strict UTF8 converse over accepted5663.
Only --audit launches a checker. Preparation and review do not probe host memory.
"""
import argparse, ast, collections, fcntl, hashlib, importlib.util, json, os, platform, re, shutil, subprocess, time
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
NATIVE = ROOT.parent / '.proof-native'
PARENT = ROOT / 'verification/x64/verify_checker_typed_name_number_intern_native.py'
with PARENT.open('rb') as parent_stream:
    fcntl.fcntl(parent_stream.fileno(),48,1)
    assert hashlib.file_digest(parent_stream,'sha256').hexdigest() == '5a8f50520492e5a6fcbca920f87dd496e41549c5e9f5329312fb9c52f623428a'
spec = importlib.util.spec_from_file_location('utf8_accepted_parent', PARENT)
parent = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parent)
base, digest, memory, write = parent.base, parent.digest, parent.memory, parent.write
GUARDS, CATEGORIES = parent.GUARDS, parent.CATEGORIES
PRIOR = ROOT / 'verification/x64/checker-typed-name-number-intern-checkpoint.json'
POLICY = ROOT / 'verification/logs/x64-string-utf8-converse-small-kernel-policy-review.json'
PROPOSAL = ROOT / 'verification/logs/x64-string-utf8-converse-native-audit-proposal.json'
OBJECTS = NATIVE / 'x64-string-utf8-converse5677'
WORK = NATIVE / 'x64-string-utf8-converse-work'
IMPORT_MANIFEST = ROOT / 'verification/logs/x64-string-utf8-converse-native-import-pairs.json'
ARCHIVE = ROOT / 'verification/logs/x64-string-utf8-converse-native-firstcheck-attempts.json'
REPAIR_REVIEW = ROOT / 'verification/logs/x64-string-utf8-converse-proof-repair-review.json'
NEW_TARGETS = ['ScanUtf8DecodeEncode']
IMPORT_TARGETS = ['ScanDecodedBytes', 'ScanUtf8Size', 'ScanDecodedScalars', 'ScanUtf8Cursor', 'ScanUtf8Library', 'StringCursorFold', 'ScanDecimalRender', 'DisplayAccumulator', 'DisplayEscape', 'DisplayIdentifier', 'DisplayName', 'DisplayStringCursor', 'StringStorage']
TARGETS = IMPORT_TARGETS + NEW_TARGETS
LIMITS = dict(seconds=45, rss_kib=393216, host_actually_free_kib=1048576,
              host_memory_free_percentage=50, sampling_seconds=0.05)
SCOPE = 'Exact strict UTF8 decoder converse reconstructs the original successful byte list and establishes the pure String encoding-witness invariant. Thirteen previously accepted Main source/object pairs are explicitly kernel checked together with the one newly compiled converse; the prior5663 x64 pairs remain distinct. Physical String/RSlice interner execution, promotion/reset lifetimes, native String/hash realization, enclosing checker/install/fold and HOL/Main/actual ABI/ISA endpoints and final recursive audits remain open.'



def clean(text):
    return re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)

def frozen_source(name):
    assert name in NEW_TARGETS
    original = ROOT / 'verification/logs/x64-string-utf8-converse-originals' / (name + '.v')
    assert clean(original.read_text()) == clean((ROOT / 'rocq' / (name + '.v')).read_text()), name


def evidence():
    assert digest(PRIOR) == 'c959b4c7c7a65984918740ad769d364c0229586d508968eaa73b5f8b2fbcdd5d'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and not prior['full_port_complete']
    audit = prior['audit']
    assert audit['exit_code'] == 0 and audit['resource_stop'] is None and audit['monitor_error'] is None
    assert audit['all_four_assumption_categories_empty']
    assert digest(Path(audit['kernel_log'])) == audit['kernel_log_sha256']
    raw = Path(audit['kernel_log']).read_text()
    assert all(re.search(re.escape(label) + r'\s*<none>', raw) for label in CATEGORIES)
    previous = {**prior['dependencies'], **prior['targets']}
    assert len(previous) == 5663 and set(previous).isdisjoint(TARGETS)
    assert len(prior['canonical_object_stores']) == 25
    seen = set()
    for store in prior['canonical_object_stores']:
        assert seen.isdisjoint(store['pairs'])
        seen.update(store['pairs'])
        assert {name: previous[name] for name in store['pairs']} == store['pairs']
        directory = Path(store['directory'])
        assert directory.parent == NATIVE
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        base.check_pairs(directory, store['pairs'])
    assert seen == set(previous)
    assert prior['native_checked_object_roots'] == [s['directory'] for s in prior['canonical_object_stores']]
    base.check_files({**prior['files'], **prior['supplemental_files']})
    provenance = base.runtime(prior['installed_library_inventory'])
    compiler = Path(provenance['prefix']) / 'bin/coqc'
    assert str(compiler) == prior['compilation']['compiler']
    assert digest(compiler) == prior['compilation']['compiler_sha256']
    assert digest(IMPORT_MANIFEST) == '9199b478c9156703990e4da13cb431d1bdb817a8177d94faf7516af0c0d2194e'
    imports = json.loads(IMPORT_MANIFEST.read_text())
    base.check_files(imports['evidence_pins'])
    assert imports['ordered_imports'] == IMPORT_TARGETS
    assert len(imports['pairs']) == len(set(IMPORT_TARGETS)) == 13
    imported = imports['pairs']; assert set(imported) == set(IMPORT_TARGETS)
    import_directory = Path(imports['import_directory'])
    assert import_directory == NATIVE / 'x64-string-utf8-converse-imports'
    assert {p.name for p in import_directory.iterdir()} == {n+e for n in IMPORT_TARGETS for e in ['.v','.vo']}
    base.check_pairs(import_directory, imported)
    main = json.loads((ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json').read_text())
    assert main['retained_build'] == main['kernel_checked_build']
    assert main['installed_library_inventory'] == prior['installed_library_inventory']
    rows = imports['existing_closure_pairs']; assert len(rows) == len({r['module'] for r in rows}) == 36
    overlap = 0
    for row in rows:
        name = row['module']; pair = main['objects'][name]
        assert pair['source_sha256'] == row['source_sha256'] and pair['object_sha256'] == row['object_sha256']
        assert digest(ROOT / 'rocq' / (name+'.v')) == pair['source_sha256']
        base.check_pairs(Path(main['retained_build']), {name:pair})
        if name in imported:
            assert pair == imported[name]
        else:
            overlap += 1
            assert previous[name]['source_sha256'] == pair['source_sha256'] and previous[name]['object_sha256'] == pair['object_sha256']
    assert overlap == 23
    available = set(previous)
    for name in IMPORT_TARGETS:
        row = next(r for r in rows if r['module'] == name)
        assert set(row['dependencies']) <= available
        available.add(name)
    assert len(available) == 5676
    assert digest(ARCHIVE) == '87f011f6d238cc367aea96eee6cc0affa9e1eb192ef4a7405af6ace00c2f9bd9'
    archive = json.loads(ARCHIVE.read_text()); base.check_files(archive['files'])
    assert archive['ordered_targets'] == NEW_TARGETS
    attempts = ROOT / archive['attempt_directory']
    records = sorted(attempts.glob('*-attempt*.json'))
    assert [p.name for p in records] == [f'ScanUtf8DecodeEncode-attempt{i:02d}.json' for i in range(1,5)]
    firstcheck = json.loads((ROOT / 'verification/logs/x64-string-utf8-converse-firstcheck-plan.json').read_text())
    tried, ordinary, rss_stops, succeeded = [], [], [], {}
    for record in records:
        q = json.loads(record.read_text()); name = q['module']
        assert name in NEW_TARGETS and q['guards'] == LIMITS and q['monitor_error'] is None
        assert digest(record.with_suffix('.v')) == q['source_sha256']
        assert digest(record.with_suffix('.log')) == q['log_sha256']
        assert q['compiler_sha256'] == digest(compiler)
        assert q['environment'] == prior['compilation']['environment'] == firstcheck['compiler_environment']
        assert q['command'] == firstcheck['compiler_command']
        assert q['minimum_host_actually_free_kib'] >= LIMITS['host_actually_free_kib']
        assert q['minimum_host_memory_free_percentage'] >= LIMITS['host_memory_free_percentage']
        assert q['seconds'] <= LIMITS['seconds']
        tried.append((name,q['source_sha256']))
        if q['resource_stop'] is not None:
            assert record.name == 'ScanUtf8DecodeEncode-attempt03.json'
            assert q['exit_code'] == -15
            stop = q['resource_stop']
            assert q['peak_rss_kib'] == stop['rss_kib'] == 394416 > LIMITS['rss_kib']
            assert q['minimum_host_actually_free_kib'] == stop['host_actually_free_kib'] == 7918816
            assert stop['host_memory_free_percentage'] == 83
            assert round(stop['seconds'],2) <= q['seconds'] <= LIMITS['seconds']
            rss_stops.append(str(record.relative_to(ROOT)))
        else:
            assert q['peak_rss_kib'] <= LIMITS['rss_kib']
            if q['exit_code'] == 0:
                assert record.name == 'ScanUtf8DecodeEncode-attempt04.json'
                assert 'Closed under the global context' in record.with_suffix('.log').read_text()
                assert str(record.relative_to(ROOT)) == archive['successful_targets'][name]['selected_receipt']
                succeeded[name] = {k:q[k] for k in ['source_sha256','object_sha256']}
            else:
                assert q['exit_code'] == 1
                ordinary.append(str(record.relative_to(ROOT)))
    good = []
    observations = sorted((attempts/'prelaunch-observations').glob('*.json'))
    assert len(observations) == 4
    for path in observations:
        q = json.loads(path.read_text())
        assert q['unchanged_limits'] == LIMITS
        assert digest(Path(q['helper_path'])) == q['helper_sha256']
        assert q['required_prelaunch_actually_free_kib'] == 1441792
        mem = q['memory_sample']
        assert mem['host_actually_free_kib'] >= 1441792 and mem['host_memory_free_percentage'] >= 50
        assert q['captured_free_meets_floor'] and q['captured_percentage_meets_floor']
        good.append((q['module'],q['source_sha256']))
    assert collections.Counter(good) == collections.Counter(tried)
    assert len(ordinary) == archive['ordinary_failures'] == 2 and ordinary == archive['ordinary_failure_records']
    assert len(rss_stops) == archive['resource_stops'] == 1 and rss_stops == archive['rss_guard_stops']
    assert archive['deadline_guard_stops'] == archive['host_memory_guard_stops'] == archive['superseded_successes'] == []
    assert archive['compiler_attempts'] == 4 and archive['compiler_successes'] == 1
    assert archive['prelaunch_stops'] == archive['monitor_errors'] == 0
    assert set(succeeded) == set(NEW_TARGETS)
    assert {p.stem for p in WORK.glob('*.vo')} == set(NEW_TARGETS)
    base.check_pairs(WORK,succeeded)
    for name,pair in succeeded.items():
        frozen_source(name)
        assert digest(ROOT/'rocq'/(name+'.v')) == pair['source_sha256']
        assert pair == {k:archive['successful_targets'][name][k] for k in pair}
    assert succeeded['ScanUtf8DecodeEncode'] == dict(source_sha256='7e1c10dd1c1ebdb6246926d91b2f06f742b19f9d2204dfaf46911ea0c485e676',object_sha256='011481e36609505e0bc1248317bdb9e9d77e7f4ec13f92d980e1e40a3144c1ea')
    assert digest(REPAIR_REVIEW) == '146b992437a287606b5695c16166930f7a7b661b5d65b261545e49130d310c76'
    assert digest(POLICY) == 'd86c3b0ae948b7542aa875bae84c028930e9dcbe185108989add4a8277168fb3'
    policy = json.loads(POLICY.read_text())
    assert policy['guards'] == GUARDS and policy['actual_free_admission_kib'] == 1835008
    assert GUARDS == dict(rss_limit_kib=786432,host_actually_free_kib_floor=1048576,host_memory_free_percentage_floor=50,sampling_seconds=.05,additional_time_limit_seconds=600)
    targets = {**imported,**succeeded}
    assert len(targets) == len(TARGETS) == 14 and set(targets) == set(TARGETS)
    work = {name:import_directory for name in IMPORT_TARGETS}
    work.update({name:WORK for name in NEW_TARGETS})
    return prior, previous, targets, [(ARCHIVE,archive)], work, provenance


def configuration(manifest, provenance):
    command = [str(Path(provenance['prefix']) / 'bin/coqchk'), '-silent', '-o', '-coqlib', str(NATIVE / 'linux-coqlib')]
    for directory in manifest['native_checked_object_roots']:
        command += ['-R', directory, 'ConLeche']
    command += manifest['recursively_rechecked_standard_roots']
    for name in TARGETS: command += ['-norec', 'ConLeche.' + name]
    assert platform.system() == 'Darwin' and platform.machine() == 'arm64'
    return dict(status='prepared for independent review; no checker launched', source_object_pairs=5677,
        prior_pairs=5663, imported_targets=IMPORT_TARGETS, newly_compiled_targets=NEW_TARGETS, new_targets=TARGETS, candidate_manifest_sha256=digest(OBJECTS/'checkpoint.json'),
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
    imports = json.loads(IMPORT_MANIFEST.read_text())
    for path,expected in imports['evidence_pins'].items():
        path = Path(path)
        if path.is_relative_to(ROOT):files[str(path.relative_to(ROOT))] = expected
    for path in [PRIOR,PARENT,POLICY,IMPORT_MANIFEST,REPAIR_REVIEW,Path(__file__)]:
        files[str(path.relative_to(ROOT))] = digest(path)
    base.check_files(files)
    OBJECTS.mkdir()
    for name in TARGETS:
        for suffix in ['.v','.vo']:
            dest = OBJECTS/(name+suffix)
            with (work[name]/dest.name).open('rb') as inp, dest.open('xb') as out:
                fcntl.fcntl(inp.fileno(),48,1)
                for chunk in iter(lambda:inp.read(65536),b''):out.write(chunk)
                out.flush();os.fsync(out.fileno())
            dest.chmod(0o444)
    base.check_pairs(OBJECTS,targets)
    canonical = prior['canonical_object_stores'] + [dict(directory=str(OBJECTS),kind='thirteen exact Main imports plus one strict UTF8 converse; all fourteen explicitly kernel checked',pairs=targets)]
    manifest = dict(scope=SCOPE, full_port_complete=False, audit_pending=True,
        audit_kind='thirteen Main imports plus one freshly compiled target explicitly checked with exact accepted5663 dependency reuse',
        dependency_count=5663, dependencies=previous, prior_audited_pair_count=5663,
        imported_module_count=13, imported_modules=imports['pairs'],
        newly_compiled_module_count=1,newly_compiled_modules={name:targets[name] for name in NEW_TARGETS},
        targets=targets,target_modules=TARGETS,manual_target_modules=TARGETS,generated_target_modules=[],canonical_object_stores=canonical,
        native_checked_object_roots=[s['directory'] for s in canonical],
        object_store_scope='Twenty-six disjoint stores; all thirteen imports and the one new converse explicitly kernel checked.',
        files=files,supplemental_files={},installed_library_inventory=prior['installed_library_inventory'],
        compilation=dict(compiler=prior['compilation']['compiler'],compiler_sha256=prior['compilation']['compiler_sha256'],
            environment=prior['compilation']['environment'],successful_targets={name:targets[name] for name in NEW_TARGETS},
            imported_targets=imports['pairs'],import_manifest=str(IMPORT_MANIFEST.relative_to(ROOT)),import_manifest_sha256=digest(IMPORT_MANIFEST),
            attempt_archives={str(p.relative_to(ROOT)):digest(p) for p,_ in archives}),
        recursively_rechecked_standard_roots=prior['recursively_rechecked_standard_roots'],rocq_version=prior['rocq_version'],
        prior_checkpoint=str(PRIOR.relative_to(ROOT)),prior_checkpoint_sha256=digest(PRIOR),
        kernel_policy_review=str(POLICY.relative_to(ROOT)),kernel_policy_review_sha256=digest(POLICY),final_recursive_audit_required=True)
    write(OBJECTS/'checkpoint.json',manifest);write(OBJECTS/'modules.json',list(previous)+TARGETS)
    write(PROPOSAL,configuration(manifest,provenance))
    print('PREPARED_NATIVE5677_METADATA_ONLY; no checker or host probe launched')


def review():
    prior, previous, targets, archives, work, provenance = evidence()
    manifest=json.loads((OBJECTS/'checkpoint.json').read_text())
    assert manifest['audit_pending'] and 'audit' not in manifest
    assert manifest['dependencies']==previous and manifest['targets']==targets
    imports=json.loads(IMPORT_MANIFEST.read_text())
    assert manifest['prior_audited_pair_count']==manifest['dependency_count']==5663
    assert manifest['imported_module_count']==13 and manifest['imported_modules']==imports['pairs']
    assert manifest['newly_compiled_module_count']==1 and manifest['newly_compiled_modules']=={name:targets[name] for name in NEW_TARGETS}
    assert manifest['target_modules']==manifest['manual_target_modules']==TARGETS and not manifest['generated_target_modules']
    assert manifest['compilation']['successful_targets']==manifest['newly_compiled_modules']
    assert manifest['compilation']['imported_targets']==imports['pairs']
    expected=prior['canonical_object_stores']+[dict(directory=str(OBJECTS),kind='thirteen exact Main imports plus one strict UTF8 converse; all fourteen explicitly kernel checked',pairs=targets)]
    assert manifest['canonical_object_stores']==expected and len(expected)==26
    assert manifest['native_checked_object_roots']==[s['directory'] for s in expected]
    assert {p.stem for p in OBJECTS.glob('*.vo')}==set(TARGETS)
    base.check_pairs(OBJECTS,targets);base.check_files(manifest['files'])
    names=json.loads((OBJECTS/'modules.json').read_text())
    assert len(names)==len(set(names))==5677 and names==list(previous)+TARGETS
    proposal=json.loads(PROPOSAL.read_text())
    assert proposal==configuration(manifest,provenance)
    assert proposal['command'].count('-norec')==14
    assert manifest['recursively_rechecked_standard_roots']==['Stdlib.Arith.PeanoNat','Corelib.ssr.ssrunder']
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
        print('X645677_NATIVE_KERNEL_CHECKER_EXIT=' + str(code) + '; exclusive hold may be released', flush=True)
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
    print('NATIVE5677_AUDIT_RESULT', json.dumps(manifest['audit'], sort_keys=True), flush=True)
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
        review();print('REVIEWED_NATIVE5677_METADATA_ONLY; no checker or host probe launched')
    else:audit()
