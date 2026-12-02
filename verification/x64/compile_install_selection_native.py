import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time, resource
from pathlib import Path

ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-install-selection-work'
PRIOR_OBJECTS = NATIVE / 'x64-install-pins5377'
GENERATED = NATIVE / 'x64-install-selection-generated'
LOGS = NATIVE / 'x64-install-selection-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-install-pins-checkpoint.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
IMPORTS = Path('/tmp/x64-install-selection-main4418-import-proposal.json')
IMPORT_REVIEW = Path('/tmp/x64-install-selection-main4418-root-import-review.json')
IMPORT_COPY = Path('/tmp/x64-install-selection-main4418-copy-receipt.json')
IMPORT_OBJECTS = NATIVE / 'x64-install-selection-main4418-imports'
MODULES = ['AguaLInstallSourceSelection']
LIMITS = {'seconds': 45, 'rss_kib': 1258291, 'host_actually_free_kib': 2097152,
          'host_memory_free_percentage': 20, 'sampling_seconds': 0.05}
def sha(path):
    with path.open('rb') as stream:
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
    assert sha(PRIOR) == 'ac7c5aab328fb31d255bdf4d890ba5d28855af539fb7e1154302c6a7dffa2c16'
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    assert prior['audit']['all_four_assumption_categories_empty']
    assert prior['audit']['resource_stop'] is None and prior['audit']['monitor_error'] is None
    assert prior['canonical_object_root'] == str(PRIOR_OBJECTS)
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5377
    for name, pair in pairs.items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(PRIOR_OBJECTS / (name + suffix)) == pair[key], (name, suffix)
    assert sha(IMPORTS) == sha(IMPORT_REVIEW) == '2bdd85eed081de1109f59843c08dcb4d5bd100a049c50b68ef2a4eb988ef51ca'
    assert sha(IMPORT_COPY) == '8b5a52f8a47162a2c03e71d7a7669e1243e23823b6d61d6c7a4230adc1a2026c'
    imported = json.loads(IMPORTS.read_text())
    copied = json.loads(IMPORT_COPY.read_text())
    assert copied['directory'] == str(IMPORT_OBJECTS) and copied['files'] == 240
    assert copied['modules'] == imported['new_imported_modules']
    assert imported['imported_module_count'] == len(imported['new_imported_modules']) == 120
    assert not (set(imported['new_imported_modules']) & set(pairs))
    provider_path = ROOT / imported['provider_checkpoint']
    assert sha(provider_path) == imported['provider_checkpoint_sha256']
    provider = json.loads(provider_path.read_text())
    assert provider['module_count'] == 4418 and provider['assumption_categories'] == 'all four empty'
    recursive = imported['fully_recursive_provenance']
    audited_path = ROOT / recursive['checkpoint']
    assert sha(audited_path) == recursive['checkpoint_sha256']
    audited = json.loads(audited_path.read_text())
    assert audited['module_count'] == 3070 and audited['assumption_categories'] == 'all four empty'
    assert sha(ROOT / audited['kernel_log']) == audited['kernel_log_sha256'] == recursive['kernel_log_sha256']
    kernel_text = (ROOT / audited['kernel_log']).read_text()
    for category in ['Axioms:', 'Constants/Inductives relying on type-in-type:', 'Constants/Inductives relying on unsafe (co)fixpoints:', 'Inductives whose positivity is assumed:']:
        assert re.search(re.escape(category) + r'\s*<none>', kernel_text)
    assert len(imported['existing_prior_overlap']) == 76
    for name, pair in imported['existing_prior_overlap'].items():
        for key in ['source_sha256', 'object_sha256']:
            assert pair[key] == pairs[name][key] == audited['objects'][name][key] == provider['objects'][name][key]
    for name, pair in imported['new_imported_modules'].items():
        assert pair == audited['objects'][name] == provider['objects'][name]
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(IMPORT_OBJECTS / (name + suffix)) == pair[key], (name, suffix)
        assert sha(ROOT / 'rocq' / (name + '.v')) == pair['source_sha256']
    assert {p.name for p in IMPORT_OBJECTS.iterdir()} == {name + suffix for name in copied['modules'] for suffix in ['.v', '.vo']}
    assert not (set(MODULES) & (set(pairs) | set(copied['modules'])))
    assert BUILD.is_dir() and {p.stem for p in BUILD.glob('*.vo')} <= set(MODULES)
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
    command = [str(compiler), '-coqlib', str(NATIVE / 'linux-coqlib'), '-R', str(PRIOR_OBJECTS), 'ConLeche', '-R', str(IMPORT_OBJECTS), 'ConLeche', '-R', '.', 'ConLeche', path.name]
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
    print(json.dumps({'status': 'metadata only; no compiler launched', 'prior_pairs': 5377, 'prior_checkpoint_sha256': sha(PRIOR),
                     'compiler': str(compiler), 'compiler_sha256': sha(compiler), 'provenance_sha256': sha(PROVENANCE),
                     'imported_main4418_pairs': 120, 'import_proposal_sha256': sha(IMPORTS),
                     'imported_modules': json.loads(IMPORTS.read_text())['new_imported_modules'],
                     'import_object_directory': str(IMPORT_OBJECTS),
                     'guards': LIMITS, 'source_hashes': {name: sha(source(name)) for name in MODULES},
                     'environment': environment, 'host_memory': memory()}, indent=2))
else:
    assert args.modules
    for name in args.modules:
        check(name, compiler, environment)
    verify()
