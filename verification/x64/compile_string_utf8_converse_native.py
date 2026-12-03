#!/usr/bin/env python3
"""Serial UTF-8 converse firstcheck with13 exact Main imports over accepted5663.
Metadata mode verifies pins only; --compile is required for a compiler launch.
Future kernel acceptance must explicitly recheck all13 imports and the new target.
"""
import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path
ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-string-utf8-converse-work'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-string-utf8-converse-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-typed-name-number-intern-checkpoint.json'
ACCEPTED_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
IMPORT_OBJECTS = NATIVE / 'x64-string-utf8-converse-imports'
PRIOR_ROOTS = ACCEPTED_ROOTS + [IMPORT_OBJECTS]
IMPORT_MANIFEST = ROOT / 'verification/logs/x64-string-utf8-converse-native-import-pairs.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
SOURCE_CHECKPOINT = ROOT / 'verification/logs/x64-string-utf8-converse-source-checkpoint.json'
MAIN_CHECKPOINT = ROOT / 'verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json'
MODULES = ['ScanUtf8DecodeEncode']
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
LAST_MEMORY_SAMPLE = None
EVIDENCE_PINS = {'/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/checker-typed-name-number-intern-checkpoint.json': 'c959b4c7c7a65984918740ad769d364c0229586d508968eaa73b5f8b2fbcdd5d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-number-intern-root-endpoint-review.json': '1802c3c8d7c2380d322ca5d8a4e54ada8e25775fd29afa88b03537a70e0b3a8f', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-worker-claim-machine-closure-checkpoint.json': 'e1dc5419c741e412f9c1c0631de22b3559946065bd3634b541bb48f346cdec7d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-source-checkpoint.json': 'ab8da08a53b00accfc26a40da3b2142ac6a16dc1e4c225041b162cc67e4d0e56', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-source-review.json': '1dad25979f16f0e56dec7d9f6cae185fc498089af6d02c0f3464d39c720d16bb', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-main-dependency-review.json': 'd8d032d8abaa2944762060c38b3672a5f893fd3701c498d5e82a1314dc5749a1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/x64/compile_typed_name_number_intern_native_v2.py': 'd4acdd79a1d0d57f596e25f5cf4dfdf335875ec0616f8233102832834494f570', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-native-toolchain-checkpoint.json': 'ed6731824795a69cc9aa684fd8aabb12a67aad855e0f83551a50248cea80fe3c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-worker-claim-machine-native-audit-proposal-v1.json': '51c67f769090abf35e0d7a147fd7b3c0fe79d1bfbf7844fc2c0849feceea86e1', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-worker-claim-machine-native-kernel-attempt1-receipt.json': 'f4573be5c414e5d10fbe28f364faddacca0b52266bcb9257f6181e3d03ba57f8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-worker-claim-machine-native-kernel-attempt1.log': '68a0a1dd226a4b846221d4c307990a7a7cb475eea67f9a0a2aa98cd96669e349', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/rocq-parallel-selected-record-call-closure-checkpoint.json': '3a4fc36e6d7d9c6ca8f08adf9a8fc95060df5040152059c6b39628d75b5738f0', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-typed-name-string-bridge-plan.json': 'a762adb50e887edcfd013e3430b4068bc9222d49950c0db9d96e9c1b9e613d03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/Scan.v': 'cb8e377fdf484e7c8735df85c539880e70306b4e23076eff318644a0a2188f9c', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8ByteClass.v': '16f027b975285959add2297273a62110f64bb8ef3022103152ad5b8496087b81', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8CheckedRange.v': '259b3d9d736434b512a1cedb29267f63512f726411fdf62070e859137d276ad8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Scalar.v': 'd94854e3e8ff8170379bdd7c31a24c3e2fe36c82755fcc8a1a5a3556e46c912e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8List.v': '506c153d06b01062d769e17915396a0170f19a3e99786b413c7bf7c5e9742300', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Encode.v': 'efbb7fdc42bcf68d17885c65687edabb516f2d30b73122037be3a5adc433577d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Roundtrip.v': 'bfe4dbf6152eef88b7fab02bcb0f1a2283a634631675519f49bf02438b626c2a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanDecodedBytes.v': '802073431dc82e06ca8f1d7e47eeda1104d050f32f4521ca43ce40527cea92de', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanDecodedScalars.v': '30b814684cb8991d7974c31524c7f5b6344fd29e39c789f5b20e1217a603ec03', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/StringStorage.v': '0993f4572d2e381fe7b3e40304c8a24cce8b473f43680b5cc1b22c27141ea583', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Checked.v': 'ab2f44d9f080d4cc54fc93628c9b48719cac24ba7352c887b98b0d56260d31d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Assembly.v': '4c26ea2bbfc67a70b1d9b47b7377e372c89100ac4e940200fcc167809e43654d', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/rocq/ScanUtf8Size.v': '97330f220cd76d03dd5987c6e662bbc977842f1485d3959778ba9b2851e476b8', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/lean-toolchain': '0816e18fa571a1477a94f003204969289f1903622cedc5b39dee12f4376f084a', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/LitRefine.lean': '0a0232aa939cb86adbc84d063a8ffc29eab95a0ae785c7a09bac47898d52d1bd', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/upstream-con-agua/ConAgua/Arena/NStrRefine.lean': 'f7a601ee59b35aa0e91aeedfda2cd0a3f6869cc23bd0b7d28f2b5f128fac42c5', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Prelude.lean': '3344cf9b303feb42a03da1c25e397c452829f4fa326cd0a8ba96b778f753ba97', '/Users/fawadhaider/.elan/toolchains/leanprover--lean4-nightly---nightly-2026-10-20/src/lean/Init/Data/String/Decode.lean': '023556bfa2af353c37fef915f723c21e167ae671b1ecb07be2729d26cdb58d43', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-ground-step-native-audit-proposal.json': '7b0249cacf345dc2c91eaea69a024fd198eeb069fe665949830d85ba29bfc8d9', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-originals/ScanUtf8DecodeEncode.v': 'f3e1a6c9059b0833ef2d445729ff0518b3b161bb660c6356067f50039d8b568e', '/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port/verification/logs/x64-string-utf8-converse-native-import-pairs.json': '9199b478c9156703990e4da13cb431d1bdb817a8177d94faf7516af0c0d2194e'}

def sha(path):
    with path.open('rb') as stream:
        fcntl.fcntl(stream.fileno(), 48, 1)  # Darwin F_NOCACHE on this read-only descriptor.
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def memory():
    global LAST_MEMORY_SAMPLE
    vm_start = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    text = subprocess.check_output(['/usr/bin/vm_stat'], text=True)
    vm_end = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    size = int(re.search(r'page size of (\d+) bytes', text).group(1))
    pages = int(re.search(r'^Pages free:\s*(\d+)\.', text, re.M).group(1))
    pressure_start = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
    pressure_end = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    percentage = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
    LAST_MEMORY_SAMPLE = {
        'vm_stat_command': ['/usr/bin/vm_stat'], 'vm_stat_raw': text,
        'vm_stat_started': vm_start, 'vm_stat_finished': vm_end,
        'page_size_bytes': size, 'free_pages': pages, 'host_actually_free_kib': pages * size // 1024,
        'memory_pressure_command': ['/usr/bin/memory_pressure', '-Q'], 'memory_pressure_raw': pressure,
        'memory_pressure_started': pressure_start, 'memory_pressure_finished': pressure_end,
        'host_memory_free_percentage': percentage,
        'timing_scope': 'Command start/end brackets, not atomic snapshots; vm_stat is sampled first.'}
    return pages * size // 1024, percentage

def preserve_prelaunch_observation(name, source_digest, free, percentage):
    assert LAST_MEMORY_SAMPLE is not None
    assert LAST_MEMORY_SAMPLE['host_actually_free_kib'] == free
    assert LAST_MEMORY_SAMPLE['host_memory_free_percentage'] == percentage
    started = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    command = ['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())]
    sample = subprocess.run(command, text=True, capture_output=True)
    finished = {'unix_seconds': time.time(), 'monotonic_seconds': time.monotonic()}
    raw_rss = sample.stdout.strip()
    rss = int(raw_rss) if sample.returncode == 0 and raw_rss.isdigit() else None
    data = {'scope': 'Observation before unchanged prelaunch assertions. No compiler has been launched.',
            'module': name, 'source_sha256': source_digest, 'helper_path': str(Path(__file__).resolve()),
            'helper_sha256': sha(Path(__file__)), 'helper_pid': os.getpid(),
            'memory_sample': LAST_MEMORY_SAMPLE, 'self_rss_command': command,
            'self_rss_started': started, 'self_rss_finished': finished,
            'self_rss_exit': sample.returncode, 'self_rss_raw_stdout': sample.stdout,
            'self_rss_raw_stderr': sample.stderr, 'self_current_rss_kib': rss,
            'self_peak_rss_kib': resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
            'rss_scope': 'Darwin ps current helper RSS and getrusage peak helper RSS; neither is compiler RSS.',
            'unchanged_limits': LIMITS,
            'required_prelaunch_actually_free_kib': LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'],
            'captured_free_meets_floor': free >= LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'],
            'captured_percentage_meets_floor': percentage >= LIMITS['host_memory_free_percentage']}
    directory = LOGS / 'prelaunch-observations'
    directory.mkdir(exist_ok=True)
    number = 1
    while (directory / f'{name}-sample{number:03d}.json').exists():
        number += 1
    path = directory / f'{name}-sample{number:03d}.json'
    with path.open('x') as output:
        output.write(json.dumps(data, indent=2) + '\n')
        output.flush()
        os.fsync(output.fileno())
    print('PRESERVED_PRELAUNCH_OBSERVATION', str(path), free, percentage, rss, flush=True)

def verify_evidence():
    for path, expected in EVIDENCE_PINS.items():
        assert sha(Path(path)) == expected, path
    checkpoint = json.loads(SOURCE_CHECKPOINT.read_text())
    assert checkpoint['module'] == MODULES[0]
    original = ROOT / checkpoint['immutable_original']
    assert sha(original) == checkpoint['original_sha256'] == checkpoint['source_sha256']
    # Later proof-only elaboration repairs are permitted, with every actual attempt archived.
    clean = lambda text: re.sub(r'\bProof\.(.*?)\bQed\.', 'Proof. <body> Qed.', text, flags=re.S)
    assert clean(original.read_text()) == clean((ROOT / checkpoint['source']).read_text())
    return checkpoint


def verify():
    verify_evidence()
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert sha(Path(prior['audit']['kernel_log'])) == prior['audit']['kernel_log_sha256']
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5663 and len(prior['canonical_object_stores']) == 25
    assert prior['native_checked_object_roots'] == list(map(str, ACCEPTED_ROOTS))
    seen = set()
    for store, directory in zip(prior['canonical_object_stores'], ACCEPTED_ROOTS):
        assert store['directory'] == str(directory) and directory.parent == NATIVE
        assert not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        for name, pair in store['pairs'].items():
            assert pair == pairs[name]
            for suffix, key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert sha(directory / (name + suffix)) == pair[key], (name,suffix)
    assert seen == set(pairs) and not set(MODULES).intersection(pairs)
    for name, expected in {**prior['files'], **prior['supplemental_files']}.items():
        assert sha(ROOT / name) == expected, name
    imports = json.loads(IMPORT_MANIFEST.read_text())
    main = json.loads(MAIN_CHECKPOINT.read_text())
    ordered = imports['ordered_imports']; imported = imports['pairs']
    assert len(ordered) == len(set(ordered)) == len(imported) == 13
    assert set(ordered) == set(imported) and set(imported).isdisjoint(pairs)
    assert str(IMPORT_OBJECTS) == imports['import_directory']
    assert {p.name for p in IMPORT_OBJECTS.iterdir()} == {name + suffix for name in ordered for suffix in ['.v','.vo']}
    assert main['retained_build'] == main['kernel_checked_build']
    rows = imports['existing_closure_pairs']; assert len(rows) == 36
    overlap = 0
    for row in rows:
        name = row['module']; pair = main['objects'][name]
        assert pair['source_sha256'] == row['source_sha256'] and pair['object_sha256'] == row['object_sha256']
        assert sha(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
        for suffix, key in [('.v','source_sha256'),('.vo','object_sha256')]:
            assert sha(Path(main['retained_build']) / (name + suffix)) == pair[key]
        if name in imported:
            assert imported[name] == pair
            for suffix, key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert sha(IMPORT_OBJECTS / (name + suffix)) == pair[key]
        else:
            overlap += 1
            assert pairs[name]['source_sha256'] == pair['source_sha256'] and pairs[name]['object_sha256'] == pair['object_sha256']
    assert overlap == 23
    available = set(pairs)
    for name in ordered:
        row = next(row for row in rows if row['module'] == name)
        assert set(row['dependencies']) <= available
        available.add(name)
    assert len(available) == 5676 and not set(MODULES).intersection(available)
    assert BUILD.is_dir() and {p.stem for p in BUILD.glob('*.vo')} <= set(MODULES)
    provenance = json.loads(PROVENANCE.read_text())
    assert len(provenance['native_artifact_sha256']) == 3705
    for name, expected in provenance['native_artifact_sha256'].items():
        assert sha(Path(name)) == expected, name
    assert main['installed_library_inventory'] == prior['installed_library_inventory']
    prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(prior['installed_library_inventory']) == 703
    expected_libraries = set()
    for path, expected in prior['installed_library_inventory'].items():
        assert path.startswith(prefix)
        local = NATIVE / 'linux-coqlib' / path[len(prefix):]
        assert sha(local) == expected, path
        expected_libraries.add(local)
    assert set((NATIVE / 'linux-coqlib').rglob('*.vo')) == expected_libraries
    compiler, environment = configuration(provenance)
    assert str(compiler) == prior['compilation']['compiler']
    assert sha(compiler) == prior['compilation']['compiler_sha256']
    assert environment == prior['compilation']['environment']
    return prior, provenance


def configuration(provenance):
    proposal = json.loads((ROOT / 'verification/logs/x64-ground-step-native-audit-proposal.json').read_text())
    compiler = Path(provenance['prefix']) / 'bin/coqc'
    assert provenance['native_artifact_sha256'][str(compiler)] == sha(compiler)
    return compiler, dict(proposal['native_environment'])

def source(name):
    return (GENERATED if name.startswith('AguaChecker') else ROOT / 'rocq') / (name + '.v')

def check(name, compiler, environment):
    assert name in MODULES
    LOGS.mkdir(exist_ok=True)
    number = 1
    while (LOGS / f'{name}-attempt{number:02d}.log').exists():
        number += 1
    stem = LOGS / f'{name}-attempt{number:02d}'
    path = source(name)
    digest = sha(path)
    shutil.copyfile(path, stem.with_suffix('.v'))
    shutil.copyfile(path, BUILD / path.name)
    command = [str(compiler), '-coqlib', str(NATIVE / 'linux-coqlib')] + [item for directory in PRIOR_ROOTS for item in ['-R',str(directory),'ConLeche']] + ['-R','.','ConLeche',path.name]
    free, percentage = memory()
    preserve_prelaunch_observation(name, digest, free, percentage)
    assert free >= LIMITS['host_actually_free_kib'] + LIMITS['rss_kib'], 'prelaunch cap plus floor'
    assert percentage >= LIMITS['host_memory_free_percentage']
    subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())], check=True, capture_output=True)
    started = time.monotonic()
    peak, minimum, min_percentage = 0, free, percentage
    stop, error, code = None, None, None
    with stem.with_suffix('.log').open('w', buffering=1) as log:
        log.write('EXACT_COMMAND ' + json.dumps(command) + '\nEXACT_ENVIRONMENT ' + json.dumps(environment, sort_keys=True) + '\n')
        log.write('GUARDS ' + json.dumps(LIMITS, sort_keys=True) + '\nSOURCE ' + digest + '\n')
        process = subprocess.Popen(command, cwd=BUILD, env=dict(os.environ, **environment), stdout=log, stderr=log)
        try:
            while process.poll() is None:
                sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(process.pid)], text=True, capture_output=True)
                if sample.returncode == 0 and sample.stdout.strip():
                    peak = max(peak, int(sample.stdout.strip()))
                elif process.poll() is None:
                    raise RuntimeError('RSS sampling failed for a live compiler: ' + sample.stderr.strip())
                free, percentage = memory()
                minimum, min_percentage = min(minimum, free), min(min_percentage, percentage)
                elapsed = time.monotonic() - started
                if peak > LIMITS['rss_kib'] or minimum < LIMITS['host_actually_free_kib'] or min_percentage < LIMITS['host_memory_free_percentage'] or elapsed > LIMITS['seconds']:
                    stop = {'rss_kib': peak, 'host_actually_free_kib': free, 'host_memory_free_percentage': percentage, 'seconds': elapsed}
                    log.write('RESOURCE STOP ' + json.dumps(stop) + '\n')
                    break
                time.sleep(LIMITS['sampling_seconds'])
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
        print('X64_NATIVE_FIRSTCHECK_ACTUAL_EXIT', name, code, elapsed, flush=True)
        result = {'module': name, 'source_sha256': digest, 'compiler_sha256': sha(compiler), 'exit_code': code,
                  'seconds': elapsed, 'peak_rss_kib': peak, 'minimum_host_actually_free_kib': minimum,
                  'minimum_host_memory_free_percentage': min_percentage, 'resource_stop': stop, 'monitor_error': error,
                  'guards': LIMITS, 'command': command, 'environment': environment}
        if code == 0 and not stop and not error:
            assert sha(path) == digest and sha(BUILD / path.name) == digest
            result['object_sha256'] = sha(BUILD / (name + '.vo'))
            log.write('COMPILED ' + name + ' SOURCE ' + digest + ' OBJECT ' + result['object_sha256'] + '\n')
        log.write(json.dumps(result, sort_keys=True) + '\n')
    result['log_sha256'] = sha(stem.with_suffix('.log'))
    stem.with_suffix('.json').write_text(json.dumps(result, indent=2) + '\n')
    if code or stop or error:
        raise SystemExit(1)

parser = argparse.ArgumentParser()
parser.add_argument('--compile', action='store_true')
parser.add_argument('modules', nargs='*', choices=MODULES)
args = parser.parse_args()
prior, provenance = verify()
compiler, environment = configuration(provenance)
if not args.compile:
    print(json.dumps({'status': 'metadata only; no compiler or host/process probe launched',
                     'prior_pairs': 5663, 'prior_checkpoint_sha256': sha(PRIOR),
                     'additional_exact_main_imports': 13, 'available_dependency_pairs': 5676,
                     'future_explicit_kernel_targets': json.loads(IMPORT_MANIFEST.read_text())['future_explicit_kernel_targets'],
                     'compiler': str(compiler), 'compiler_sha256': sha(compiler),
                     'provenance_sha256': sha(PROVENANCE), 'guards': LIMITS,
                     'source_hashes': {name: sha(source(name)) for name in MODULES},
                     'reviewed_original_source_sha256': json.loads(SOURCE_CHECKPOINT.read_text())['source_sha256'],
                     'environment': environment}, indent=2))
else:
    assert args.modules
    for name in args.modules:
        check(name, compiler, environment)
    verify()

