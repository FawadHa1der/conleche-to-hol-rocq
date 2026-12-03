"""Compile mutable additions against byte-identical audited Linux proof inputs.

This is a local build helper, not an acceptance gate. Every resulting object
still requires the separate independent kernel audit. This strict successor
fails closed if monitoring a live compiler fails and always reaps the child.
"""
import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import resource
import subprocess
import time

workspace = pathlib.Path(__file__).resolve().parents[2]
native = workspace / '.proof-native'
repo = workspace / 'port'
build = native / 'build'
coqlib = native / 'linux-coqlib'
prefix = native / 'opam/conleche-native'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
parser = argparse.ArgumentParser()
parser.add_argument('modules', nargs='+')
parser.add_argument('--prior-checkpoint', required=True)
parser.add_argument('--log', default=str(repo / 'verification/logs/rocq-complete-foundation-transitions-build.log'))
parser.add_argument('--time', action='store_true')
args = parser.parse_args()
prior_path = repo / args.prior_checkpoint
prior = json.loads(prior_path.read_text())
assert prior['objects'] and prior['assumption_categories'] == 'all four empty'

def verify_inputs():
    for path, digest in prior.get('transcription_files', {}).items():
        assert sha(repo / path) == digest, path
    for name, pair in prior['objects'].items():
        assert sha(repo / 'rocq' / (name + '.v')) == pair['source_sha256'], name
        for ext, key in [('.v', 'source_sha256'), ('.vo', 'object_sha256')]:
            assert sha(build / (name + ext)) == pair[key], (name, ext)
    old_prefix = '/usr/lib/aarch64-linux-gnu/ocaml/5.4.1/coq/'
    assert len(prior['installed_library_inventory']) == 703
    for path, digest in prior['installed_library_inventory'].items():
        assert path.startswith(old_prefix), path
        assert sha(coqlib / path[len(old_prefix):]) == digest, path

verify_inputs()
env = dict(os.environ, PATH=str(prefix / 'bin') + os.pathsep + os.environ['PATH'],
           OCAMLPATH=str(prefix / 'lib'), CAML_LD_LIBRARY_PATH=str(prefix / 'lib/stublibs'),
           ROCQRUNTIMELIB=str(prefix / 'lib/rocq-runtime'), OCAMLRUNPARAM='o=1')
version = subprocess.check_output([str(prefix / 'bin/coqc'), '--version'], env=env, text=True)
assert 'version 9.2' in version and 'OCaml 5.4.1' in version, version
rss_limit = 12 * 1024 * 1024
pressure_floor = 20
with pathlib.Path(args.log).open('a') as log:
    log.write('NATIVE TOOLCHAIN ' + version.replace('\n', ' ') + '\n')
    log.write(f"PRIOR{len(prior['objects'])} source/object identities and703 exact library identities verified.\n")
    log.flush()
    for module in args.modules:
        assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', module), module
        assert module not in prior['objects'], ('cannot rebuild frozen object', module)
        source = repo / 'rocq' / (module + '.v')
        source_digest = sha(source)
        (build / source.name).write_bytes(source.read_bytes())
        cmd = [str(prefix / 'bin/coqc'), '-coqlib', str(coqlib), '-R', '.', 'ConLeche']
        if args.time:
            cmd += ['-time']
        cmd += [source.name]
        log.write('BUILD ' + module + '\n')
        log.write('NATIVE COMPILER OCAMLRUNPARAM=o=1 rss_stop_threshold_kib=' + str(rss_limit)
                  + ' system_memory_free_percentage_floor=' + str(pressure_floor) + '\n')
        log.write('COMMAND ' + json.dumps(cmd) + '\n')
        log.flush()
        start = time.monotonic()
        subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(os.getpid())], check=True, capture_output=True)
        proc = subprocess.Popen(cmd, cwd=build, env=env, stdout=log, stderr=log)
        peak = 0
        min_free = 100
        stopped = False
        monitor_error = None
        try:
            while proc.poll() is None:
                time.sleep(.5)
                sample = subprocess.run(['/bin/ps', '-o', 'rss=', '-p', str(proc.pid)],
                                        text=True, capture_output=True)
                if sample.returncode or not sample.stdout.strip():
                    if proc.poll() is None:
                        raise RuntimeError('RSS sampling failed for a live compiler: ' + sample.stderr.strip())
                    break
                rss = int(sample.stdout.strip())
                peak = max(peak, rss)
                pressure = subprocess.check_output(['/usr/bin/memory_pressure', '-Q'], text=True)
                free = int(re.search(r'free percentage: (\d+)%', pressure).group(1))
                min_free = min(min_free, free)
                if rss > rss_limit or free < pressure_floor or time.monotonic() - start > 300:
                    log.write(f'RESOURCE STOP rssKiB {rss} system_memory_free_percentage {free}\n')
                    log.flush()
                    stopped = True
                    break
        except BaseException as exception:
            monitor_error = repr(exception)
            log.write('MONITOR ERROR ' + monitor_error + '\n')
            log.flush()
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
            code = proc.wait()
        elapsed = round(time.monotonic() - start, 2)
        log.write(f'EXIT {code} seconds {elapsed} peakKiB {peak} native_min_free_percentage {min_free}\n')
        log.flush()
        assert sha(source) == source_digest, ('source changed during compile', module)
        print(module, code, elapsed, peak, 'KiB', flush=True)
        if code or stopped or monitor_error:
            raise SystemExit(code or 1)
verify_inputs()
