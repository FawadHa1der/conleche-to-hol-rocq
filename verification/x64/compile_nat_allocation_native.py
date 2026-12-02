import argparse, hashlib, importlib.util, json, os, re, shutil, subprocess, sys, time
from pathlib import Path

ROOT = Path('/Users/fawadhaider/code/codex-verification-of-con-leche-holight/port')
NATIVE = ROOT.parent / '.proof-native'
BUILD = NATIVE / 'x64-ground-loop-work'
GENERATED = NATIVE / 'x64-nat-allocation-generated'
LOGS = NATIVE / 'x64-nat-allocation-firstchecks'
PRIOR = ROOT / 'verification/x64/checker-nat-record-meaning-checkpoint.json'
PROVENANCE = ROOT / 'verification/logs/rocq-native-toolchain-checkpoint.json'
MODULES = ['AguaLAllocationFrame', 'AguaLAllocationReady', 'AguaLAllocationEnvironment', 'AguaLAllocationNoteState', 'AguaLNatDepsAllocation', 'AguaLNatRecordTailFrame', 'AguaCheckerNatPinsAllocation', 'AguaCheckerNatOpNamesAllocation', 'AguaCheckerNatDivModNamesAllocation', 'AguaCheckerNatDepsAllocation', 'AguaCheckerNatRecordAllocation']
LIMITS = {'seconds': 45, 'rss_kib': 1258291, 'host_actually_free_kib': 2097152,
          'host_memory_free_percentage': 20, 'sampling_seconds': 0.05}
def sha(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()

def memory():
    text = subprocess.check_output(['/usr/bin/vm_stat'], text=True)
    size = int(re.search(r'page size of (\d+) bytes', text).group(1))
    pages = int(re.search(r'^Pages free:\s*(\d+)\.', text, re.M).group(1))
    pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
    return pages * size // 1024, int(re.search(r'free percentage: (\d+)%', pressure).group(1))

def verify():
    prior = json.loads(PRIOR.read_text())
    assert not prior['audit_pending'] and prior['audit']['exit_code'] == 0
    pairs = {**prior['dependencies'], **prior['targets']}
    assert len(pairs) == 5149
    for name, pair in pairs.items():
        for suffix, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(BUILD / (name + suffix)) == pair[key], (name, suffix)
    for name, expected in {**prior['files'], **prior['supplemental_files']}.items():
        assert sha(ROOT / name) == expected, name
    provenance = json.loads(PROVENANCE.read_text())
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
    command = [str(compiler), '-coqlib', str(NATIVE / 'linux-coqlib'), '-R', '.', 'ConLeche', path.name]
    free, percentage = memory()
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
    print(json.dumps({'status': 'metadata only; no compiler launched', 'prior_pairs': 5149, 'prior_checkpoint_sha256': sha(PRIOR),
                     'compiler': str(compiler), 'compiler_sha256': sha(compiler), 'provenance_sha256': sha(PROVENANCE),
                     'guards': LIMITS, 'source_hashes': {name: sha(source(name)) for name in MODULES},
                     'environment': environment, 'host_memory': memory()}, indent=2))
else:
    assert args.modules
    for name in args.modules:
        check(name, compiler, environment)
    verify()
