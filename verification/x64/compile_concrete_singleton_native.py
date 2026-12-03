import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource, fcntl
from pathlib import Path

ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-concrete-denotation-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
GENERATED = NATIVE / 'x64-guard-small-uncached-generated'
LOGS = NATIVE / 'x64-concrete-denotation-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-level-state-invariant-checkpoint.json'
PRIOR_ROOTS = [Path(s['directory']) for s in json.loads(PRIOR.read_text())['canonical_object_stores']]
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
SELECTION_OBJECTS = NATIVE / 'x64-install-selection5498'
CALL_OBJECTS = NATIVE / 'x64-install-selected-calls5506'
CALLEE_OBJECTS = NATIVE / 'x64-erec-callees5514'
ENCLOSING_OBJECTS = NATIVE / 'x64-erec-enclosing5522'
FIELDS_OBJECTS = NATIVE / 'x64-erec-record-fields5530'
VALUE_OBJECTS = NATIVE / 'x64-install-value-protection5541'
RETURN_OBJECTS = NATIVE / 'x64-install-return-records5549'
RESET_OBJECTS = NATIVE / 'x64-install-reset-trace5556'
MODULES = ['AguaLArenaTypedNameProjection', 'AguaLArenaTypedNameDenotation', 'AguaLArenaTypedLevelDenotation', 'AguaLArenaTypedNameRank', 'AguaLArenaTypedStoreProjection', 'AguaLArenaTypedLsDenotation', 'AguaLStrLs1ConcreteDenotation']
FRESH_COMPILED_DEPENDENCIES = {'AguaLArenaTypedNameProjection': {'source_sha256': 'e08cc9b32ae7e4fdd6d764cd2ea412b64dc0b83522e30318a57392d9b7cad73b', 'object_sha256': '1dab1f8caa502acf8d9b9043ea53e207d0d03cea08157af68ee10a5179204ba2'}, 'AguaLArenaTypedNameDenotation': {'source_sha256': '84d3281a8c83afbb935bae17d10602e63027e17843efd7eba6ca494e64190867', 'object_sha256': '30b705c9b3fb76014c65dacb1e71764c002f0297cca58a1ef56f4b4e89e9f588'}, 'AguaLArenaTypedLevelDenotation': {'source_sha256': '3aaed1f422eb511b7e5d82ce64699054b22a795edbf64ff1c263ad29303e375e', 'object_sha256': '2b62d9e4f07f1027814c469968d523c6012a8b2ff7f49996d6d25e9eb641e1b5'}, 'AguaLArenaTypedNameRank': {'source_sha256': '45b1ebf0b940394c8af28042f1ce6428540665a7c316a58b2599c87df6171dc6', 'object_sha256': '0131d92db9ade70f3a541d75c3b5285a81f267f2952590f91a9887a623e523d7'}, 'AguaLArenaTypedStoreProjection': {'source_sha256': 'd55b2c85ce64167f901b672b770ede40d8d285ee28fdcdfe018fb75dc969a7ac', 'object_sha256': 'f3aaac9ed258e3b0bf43c0bcedb5b51afbe2e40c6b3c7ed92b9b902b133aa733'}, 'AguaLArenaTypedLsDenotation': {'source_sha256': 'b195df877bc469839c78f20a236e80eada48b1bbaae075e05599919f60e8a7d0', 'object_sha256': 'adf327c8e8b1dd6a4ba9c4e714796a00fb98e131ce51347a89085f0725f04e23'}}
POOL_OBJECTS = NATIVE / 'x64-install-guard-pool-work'
POOL_ATTEMPTS = ROOT / 'verification/logs/x64-install-guard-pool-native-firstcheck-attempts.json'
LIMITS = {'seconds': 45, 'rss_kib': 393216, 'host_actually_free_kib': 1048576,
          'host_memory_free_percentage': 50, 'sampling_seconds': 0.05}
def sha(path):
    with path.open('rb') as stream:
        fcntl.fcntl(stream.fileno(), 48, 1)  # Darwin F_NOCACHE on this read-only descriptor.
        return hashlib.file_digest(stream, 'sha256').hexdigest()

LAST_MEMORY_SAMPLE = None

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


def verify():
    assert sha(PRIOR) == '6d68064edab1edd1b9535e3a71889501c74e5906ef41425f6aaf2b0bd616b12d'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert sha(Path(prior['audit']['kernel_log'])) == prior['audit']['kernel_log_sha256']
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5604 and len(prior['canonical_object_stores']) == 16
    assert prior['native_checked_object_roots'] == list(map(str, PRIOR_ROOTS))
    seen = set()
    for store, directory in zip(prior['canonical_object_stores'], PRIOR_ROOTS):
        assert store['directory'] == str(directory) and directory.parent == NATIVE
        assert not seen.intersection(store['pairs'])
        seen.update(store['pairs'])
        assert {p.stem for p in directory.glob('*.vo')} == set(store['pairs'])
        for name, pair in store['pairs'].items():
            assert pair == pairs[name]
            for suffix, key in [('.v','source_sha256'),('.vo','object_sha256')]:
                assert sha(directory / (name + suffix)) == pair[key], (name,suffix)
    assert seen == set(pairs) and not set(MODULES).intersection(pairs)
    assert BUILD.is_dir() and {p.stem for p in BUILD.glob('*.vo')} <= set(MODULES)
    for name, pair in FRESH_COMPILED_DEPENDENCIES.items():
        assert sha(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
        assert sha(BUILD / (name + '.v')) == pair['source_sha256']
        assert sha(BUILD / (name + '.vo')) == pair['object_sha256']
    for name, expected in {**prior['files'], **prior['supplemental_files']}.items():
        assert sha(ROOT / name) == expected, name
    provenance = json.loads(PROVENANCE.read_text())
    assert len(provenance['native_artifact_sha256']) == 3705
    for name, expected in provenance['native_artifact_sha256'].items():
        assert sha(Path(name)) == expected, name
    prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(prior['installed_library_inventory']) == 703
    for path, expected in prior['installed_library_inventory'].items():
        assert path.startswith(prefix)
        assert sha(NATIVE / 'linux-coqlib' / path[len(prefix):]) == expected, path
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
    print(json.dumps({'status': 'metadata only; no compiler launched', 'prior_pairs': 5604, 'prior_checkpoint_sha256': sha(PRIOR),
                     'compiler': str(compiler), 'compiler_sha256': sha(compiler), 'provenance_sha256': sha(PROVENANCE),
                     'additional_imports': 0, 'additional_local_dependency_pairs': 0, 'prior_object_stores': [{'directory':store['directory'],'pair_count':len(store['pairs'])} for store in prior['canonical_object_stores']],
                     'guards': LIMITS, 'source_hashes': {name: sha(source(name)) for name in MODULES},
                     'environment': environment, 'host_memory': memory()}, indent=2))
else:
    assert args.modules
    for name in args.modules:
        check(name, compiler, environment)
    verify()
