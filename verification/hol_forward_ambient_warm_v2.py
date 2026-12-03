"""Exact sealed 36-unit extension. Does not replay any experimental target."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import time

R = Path('/work/port')
B = Path('/tmp/conleche-field-debug')
L = R / 'verification/logs'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
manifest = L / 'hol-forward-ambient-imports.json'
assert sha(manifest) == '2d3b562d601f730f898a6e1296f838b016bf8d6cb0d9c0dbe7e25947d8ba2816'
imports = json.loads(manifest.read_text())
previous = L / 'hol-forward-candidate-bootstrap-checkpoint.json'
assert sha(previous) == imports['baseline_manifest_sha256'] == '98db21222f47890edb35e7de0dde536bfce13519010f4145f46c99b681e1ca38'
prior = json.loads(previous.read_text())
assert prior['parent_pid'] == imports['baseline_parent_pid'] == 53134
assert int((B / 'forward-candidate-server.pid').read_text()) == 53134
assert Path('/proc/53134/cmdline').read_bytes() == b'ocamlrun\x00/tmp/conleche-field-debug/kernel\x00'
assert int(Path('/proc/53134/stat').read_text().rpartition(') ')[2].split()[19]) == 9264661
for ext, expected in prior['server_objects'].items():
    assert sha(B / ('forward_candidate_server' + ext)) == expected
candidate_identity = {'pid':53134,'start_ticks':9264661,
    'cmdline_hex':Path('/proc/53134/cmdline').read_bytes().hex(),
    'server_objects':prior['server_objects']}
assert not (B / 'forward-candidate-active.pid').exists()
assert not Path('/proc/53134/task/53134/children').read_text().strip()
assert sha(B / 'kernel') == prior['kernel_sha256']
old_baseline = Path('/tmp/hol-forward-candidate-baseline-units.txt')
assert sha(old_baseline) == prior['baseline_sha256']
loaded = set(old_baseline.read_text().split())
assert sorted(loaded) == prior['baseline_units']
order = imports['sealed_modules']
assert len(order) == 36 and not (set(order) & loaded)
assert not set(imports['fresh_modules']) & (set(order) | loaded)
done = set(loaded)
exports = {}
for n in order:
    item = imports['sealed_receipts'][n]
    checkpoint = R / item['checkpoint']
    assert sha(checkpoint) == item['checkpoint_sha256']
    receipt = json.loads(checkpoint.read_text())
    for pk, hk in [('log', 'kernel_log_sha256'), ('log', 'log_sha256'), ('target_log', 'target_log_sha256')]:
        if receipt.get(pk) and receipt.get(hk):
            path = R / receipt[pk]
            if not path.exists():
                path = R / 'verification' / receipt[pk]
            assert sha(path) == receipt[hk]
    for ext, identity in imports['sealed_files'][n].items():
        assert sha(B / (n.lower() + ext)) == identity
    source = R / 'hol-light' / (n.lower() + '.ml')
    assert sha(source) == imports['sealed_files'][n]['.ml']
    info = subprocess.check_output(['ocamlobjinfo', str(B / (n.lower() + '.cmo'))], text=True)
    dependencies = set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
    dependencies.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;', source.read_text(), re.M))
    assert dependencies <= done, (n, dependencies - done)
    done.add(n)
    exports[n] = re.findall(r'"(SOURCE_[A-Z0-9_]+)",\1', source.read_text())
    assert exports[n]
measured = []
for filename, seconds in [('hol-ambient-root-field-predecessor-seal.log',37.29),
                          ('hol-ambient-named-endpoint-attempt2.log',78.97),
                          ('hol-ambient-nonroot-endpoint-attempt2.log',37.05)]:
    path = L / filename
    assert path.exists()
    measured.append({'path':str(path.relative_to(R)),'sha256':sha(path),'seconds':seconds})
server_source = L / 'hol-forward-ambient-bootstrap-server.ml'
frozen = L / 'hol-forward-ambient-preflight-v2.json'
facts = {
    'status': 'exact_sealed_preflight_passed',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'previous_checkpoint': str(previous.relative_to(R)), 'previous_checkpoint_sha256': sha(previous),
    'previous_parent_pid': 53134, 'previous_parent_identity': candidate_identity,
    'previous_baseline_sha256': sha(old_baseline),
    'kernel_sha256': sha(B / 'kernel'), 'import_manifest': str(manifest.relative_to(R)),
    'import_manifest_sha256': sha(manifest), 'target_order': order, 'module_exports': exports,
    'dependency_receipts': imports['sealed_receipts'], 'target_files': imports['sealed_files'],
    'measured_reference_replays': measured,
    'measurement_scope': 'These are previously measured related cohorts; the exact 36-unit extension has not yet run.', 'baseline_units': sorted(loaded),
    'server_source': str(server_source.relative_to(R)), 'server_source_sha256': sha(server_source),
    'helper_source': str(Path(__file__).relative_to(R)), 'helper_source_sha256': sha(Path(__file__)),
    'resource_limits': {'timeout_seconds': 180, 'rss_kib': 1048576, 'minimum_available_kib': 2097152},
}
if sys.argv[1:] == ['preflight']:
    assert not frozen.exists()
    frozen.write_text(json.dumps(facts, indent=2) + '\n')
    print('PREFLIGHT PASSED:',len(order),'exact sealed units /',sum(map(len,exports.values())),'exports; Candidate53134 and Forest42205 preserved')
    sys.exit(0)
assert sys.argv[1:] == ['run']
saved = json.loads(frozen.read_text())
for key in facts:
    if key != 'recorded_utc':
        assert facts[key] == saved[key], key
server = B / 'forward_ambient_server.ml'
assert not server.exists() and not (B / 'forward-ambient-server.pid').exists()
server.write_bytes(server_source.read_bytes())
stdlib = subprocess.check_output(['ocamlc', '-where'], text=True).strip()
subprocess.run(['ocamlc', '-g', '-I', stdlib + '/unix', '-c', str(server)], check=True)
log = B / 'forward-candidate-debug.log'
offset = log.stat().st_size
started = time.monotonic()
seen = ''
peak = 0
with (B / 'forward-candidate-queue').open('w') as out:
    out.write(' '.join([str(B / (n.lower() + '.cmo')) for n in order] + [str(server.with_suffix('.cmo'))]) + '\n')
while True:
    with log.open() as stream:
        stream.seek(offset)
        seen += stream.read()
        offset = stream.tell()
    if '[FORWARD CANDIDATE READY]' in seen:
        break
    active = B / 'forward-candidate-active.pid'
    if active.exists():
        try:
            pid = int(active.read_text())
            status = Path(f'/proc/{pid}/status').read_text()
            assert int(status.split('PPid:')[1].split()[0]) == 53134
            rss = int(status.split('VmRSS:')[1].split()[0])
            peak = max(peak, rss)
            available = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
            if rss > 1048576 or available < 2097152 or time.monotonic() - started > 180:
                os.kill(pid, signal.SIGTERM)
                seen += f'\n[FORWARD AMBIENT GUARD STOP] rss={rss} available={available}\n'
                break
        except (FileNotFoundError, ProcessLookupError, IndexError):
            pass
    time.sleep(.15)
passed = '[FORWARD CANDIDATE PASS]' in seen and '[FORWARD AMBIENT SERVER STARTED]' in seen
elapsed = round(time.monotonic() - started, 2)
target_log = L / 'hol-forward-ambient-bootstrap-target.log'
assert not target_log.exists()
target_log.write_text(f'[FORWARD AMBIENT BOOTSTRAP] elapsed={elapsed} peakKiB={peak} pass={passed}\n' + seen)
print(f'WARM child exited: passed={passed}, seconds={elapsed}, peakKiB={peak}', flush=True)
assert passed, 'Preserved unsuccessful warm attempt'
for _ in range(100):
    if (B / 'forward-ambient-server.pid').exists() and Path('/tmp/hol-forward-ambient-baseline-units.txt').exists():
        break
    time.sleep(.1)
newpid = int((B / 'forward-ambient-server.pid').read_text())
assert newpid != 53134 and Path(f'/proc/{newpid}').exists()
new_base = Path('/tmp/hol-forward-ambient-baseline-units.txt')
new_loaded = set(new_base.read_text().split())
assert new_loaded == done | {'Forward_ambient_server'}
assert not set(imports['fresh_modules']) & new_loaded
assert not (B / 'forward-candidate-active.pid').exists()
assert not Path('/proc/53134/task/53134/children').read_text().strip()
assert not (B / 'forward-ambient-active.pid').exists()
assert not Path(f'/proc/{newpid}/task/{newpid}/children').read_text().strip()
assert Path('/proc/42205').exists()
assert sha(old_baseline) == prior['baseline_sha256'] and Path('/proc/53134').exists()
assert int(Path('/proc/53134/stat').read_text().rpartition(') ')[2].split()[19]) == candidate_identity['start_ticks']
assert Path('/proc/53134/cmdline').read_bytes().hex() == candidate_identity['cmdline_hex']
for ext, expected in candidate_identity['server_objects'].items():
    assert sha(B / ('forward_candidate_server' + ext)) == expected
for n, names in exports.items():
    for name in names:
        assert re.search(r'\[SOURCE [^\n]* VERIFIED\] ' + name + r'\n', seen), (n, name)
facts.update(status='passed', parent_pid=newpid, seconds=elapsed, peak_rss_kib=peak,
             baseline_units=sorted(new_loaded), baseline_sha256=sha(new_base),
             extension_count=36, theorem_count=sum(map(len,exports.values())), frozen_preflight_sha256=sha(frozen),
             server_objects={e: sha(server.with_suffix(e)) for e in ['.ml', '.cmo', '.cmi']},
             target_log=str(target_log.relative_to(R)), target_log_sha256=sha(target_log),
             scope='Only exact previously sealed dependencies replayed; no experimental target or new theorem claim. Fresh original-name integrated replay remains required.')
checkpoint = L / 'hol-forward-ambient-bootstrap-checkpoint.json'
assert not checkpoint.exists()
checkpoint.write_text(json.dumps(facts, indent=2) + '\n')
print('SEALED', newpid, len(new_loaded), sha(checkpoint))
