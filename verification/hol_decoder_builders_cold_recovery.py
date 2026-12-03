"""Isolated intermediate Builders restoration after an approved restart.

This helper never restarts Docker or modifies a sealed proof artifact. It
compiles only a fresh load driver and a fresh-path copy of the control server.
The proof objects themselves are loaded byte-for-byte from the sealed inventory.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import signal
import subprocess
import time
import uuid

p = argparse.ArgumentParser()
p.add_argument('--run-after-approved-restart', action='store_true')
p.add_argument('--verify-only', action='store_true')
p.add_argument('--seconds', type=int, default=5400)
p.add_argument('--rss-kib', type=int, default=1048576)
p.add_argument('--available-kib', type=int, default=2097152)
a = p.parse_args()
assert a.verify_only or a.run_after_approved_restart, 'Explicit recovery authorization is required.'
R = Path('/work/port')
L = R / 'verification/logs'
M = L / 'hol-decoder-builders-cold-recovery-inventory.json'
d = json.loads(M.read_text())
sha = lambda q: hashlib.sha256(Path(q).read_bytes()).hexdigest()
for path, identity in d['artifacts'].items():
    assert sha(path) == identity['sha256'], ('changed recovery artifact', path)
assert sha(d['kernel']) == d['kernel_sha256']
if a.verify_only:
    print(json.dumps({'status': 'recovery_artifact_hashes_verified_no_proof_launched',
                      'manifest_sha256': sha(M), 'proof_objects': len(d['load_order'])}))
    raise SystemExit(0)

# Check the exact preserved process identity, not merely whether its PID exists.
old = d['preserved_live_parent']
proc = Path('/proc') / str(old['pid'])
if proc.exists():
    stat = (proc / 'stat').read_text().rsplit(')', 1)[1].split()
    cmdline = (proc / 'cmdline').read_bytes().replace(b'\0', b' ').decode()
    assert not (int(stat[19]) == old['start_ticks'] and cmdline == old['cmdline']), 'The preserved Builders parent is still live.'
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ') + '-' + uuid.uuid4().hex[:8]
C = Path('/tmp') / ('conleche-builders-cold-' + stamp)
C.mkdir()
runtime = C / 'runtime'
runtime.mkdir()
server_source = Path(d['server_template']).read_text()
for old_path, new_name in [
    ('/tmp/conleche-field-debug/decoder-builders-queue', 'queue'),
    ('/tmp/conleche-field-debug/decoder-builders-debug.log', 'debug.log'),
    ('/tmp/conleche-field-debug/decoder-builders-active.pid', 'active.pid'),
    ('/tmp/conleche-field-debug/decoder-builders-server.pid', 'server.pid'),
    ('/tmp/hol-decoder-builders-baseline-units.txt', 'baseline-units.txt')]:
    assert old_path in server_source, old_path
    server_source = server_source.replace(old_path, str(runtime / new_name))
assert '/tmp/conleche-field-debug/decoder-builders-' not in server_source
server = C / 'decoder_recovered_builders_server.ml'
server.write_text(server_source)
subprocess.run(['ocamlc', '-g', '-I', '+unix', '-I', '+dynlink', '-c', str(server)], check=True)
loader = C / 'decoder_recovery_loader.ml'
loader.write_text(Path(d['loader_source']).read_text() +
                  'let () = Dynlink.loadfile ' + json.dumps(str(server.with_suffix('.cmo'))) + ';;\n')
subprocess.run(['ocamlc', '-g', '-I', '+dynlink', '-c', str(loader)], check=True)
inputs = C / 'input.txt'
inputs.write_text(str(loader.with_suffix('.cmo')) + '\nquit\n')
log = L / ('hol-decoder-builders-cold-recovery-' + stamp + '.log')
receipt = L / ('hol-decoder-builders-cold-recovery-' + stamp + '-checkpoint.json')
assert not log.exists() and not receipt.exists()
start = time.monotonic()
peak, floor, stop = 0, 1 << 50, None
page_kib = os.sysconf('SC_PAGE_SIZE') // 1024
with log.open('x') as output, inputs.open() as inp:
    child = subprocess.Popen(['ocamlrun', d['kernel']], stdin=inp, stdout=output,
                             stderr=subprocess.STDOUT, start_new_session=True,
                             env={**os.environ, 'HOLLIGHT_DIR': '/usr/share/hol-light', 'OCAMLRUNPARAM': 'o=20'})
    while child.poll() is None:
        available = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
        rss = 0
        for procstat in Path('/proc').glob('[0-9]*/stat'):
            try:
                fields = procstat.read_text().rsplit(')', 1)[1].split()
                if int(fields[2]) == child.pid:
                    rss += int(fields[21]) * page_kib
            except (FileNotFoundError, ProcessLookupError):
                pass
        peak, floor = max(peak, rss), min(floor, available)
        elapsed = time.monotonic() - start
        if rss > a.rss_kib or available < a.available_kib or elapsed > a.seconds:
            stop = {'rss_kib': rss, 'available_kib': available, 'elapsed_seconds': round(elapsed, 2)}
            os.killpg(child.pid, signal.SIGTERM)
            try:
                child.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
            break
        time.sleep(.5)
raw = log.read_text()
done = [line.removeprefix('[BUILDERS COLD DONE] ') for line in raw.splitlines()
        if line.startswith('[BUILDERS COLD DONE] ')]
expected = [d['units'][n]['object'] for n in d['load_order']]
passed = (child.returncode == 0 and stop is None and done == expected and
          '[DECODER BUILDERS SERVER STARTED]' in raw and '[FIELD DEBUG PASS]' in raw and
          '[FIELD DEBUG FAIL]' not in raw)
report = {'status': 'passed_intermediate_cold_recovery' if passed else 'cold_recovery_failed_or_guarded',
          'inventory_sha256': sha(M), 'original_builders_parent': old,
          'kernel_sha256': d['kernel_sha256'], 'elapsed_seconds': round(time.monotonic() - start, 2),
          'peak_group_rss_kib': peak, 'minimum_available_kib': floor, 'limits': vars(a),
          'stop': stop, 'exit_code': child.returncode, 'completed_proof_objects': len(done),
          'expected_proof_objects': len(expected), 'log': str(log.relative_to(R)), 'log_sha256': sha(log),
          'work_directory': str(C), 'runtime_directory': str(runtime),
          'control_artifacts': {str(q): sha(q) for q in [server, server.with_suffix('.cmo'),
                                                       server.with_suffix('.cmi'), loader,
                                                       loader.with_suffix('.cmo'), loader.with_suffix('.cmi'), inputs]},
          'lineage_limit': d['lineage_limit'], 'common_limitation': d['common_limitation'],
          'mandatory_final_replay': d['mandatory_final_replay']}
if passed:
    # The exact proof inventory is preserved; obsolete server/driver units are
    # intentionally replaced by these two new control units, not claimed equal.
    deadline = time.monotonic() + 10
    baseline = runtime / 'baseline-units.txt'
    while (not baseline.exists() or not (runtime / 'server.pid').exists()) and time.monotonic() < deadline:
        time.sleep(.1)
    actual = set(baseline.read_text().split())
    required = set(d['linked_units']) | set(d['load_order'])
    assert actual == required | {'Decoder_recovery_loader', 'Decoder_recovered_builders_server'}, sorted(actual ^ required)
    pid = int((runtime / 'server.pid').read_text())
    assert Path('/proc', str(pid), 'status').exists()
    assert not Path('/proc', str(pid), 'task', str(pid), 'children').read_text().split()
    report.update(parent_pid=pid, baseline_units=sorted(actual), baseline_sha256=sha(baseline),
                  queue=str(runtime / 'queue'), debug_log=str(runtime / 'debug.log'),
                  active_pid=str(runtime / 'active.pid'), server_pid=str(runtime / 'server.pid'))
receipt.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'seconds': report['elapsed_seconds'],
                  'completed': len(done), 'receipt': str(receipt), 'sha256': sha(receipt)}))
raise SystemExit(0 if passed else 1)
