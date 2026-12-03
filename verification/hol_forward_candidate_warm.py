"""Exact sealed 49-unit extension. Does not replay any experimental target."""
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
manifest = L / 'hol-fitted-candidate-call-imports.json'
assert sha(manifest) == '743343b29627ac3bea9d548516eb18854f84c35a51a5fb8f54069daa1d8aef33'
imports = json.loads(manifest.read_text())
previous = R / imports['baseline']
assert sha(previous) == imports['baseline_sha256']
prior = json.loads(previous.read_text())
assert prior['parent_pid'] == 42205
assert int((B / 'forward-forest-server.pid').read_text()) == 42205
assert Path('/proc/42205/cmdline').read_bytes().replace(b'\0', b' ').startswith(b'ocamlrun /tmp/conleche-field-debug/kernel')
assert not (B / 'forward-forest-active.pid').exists()
assert sha(B / 'kernel') == prior['kernel_sha256']
old_baseline = Path('/tmp/hol-forward-forest-baseline-units.txt')
assert sha(old_baseline) == prior['baseline_sha256']
loaded = set(old_baseline.read_text().split())
assert sorted(loaded) == prior['baseline_units']
order = imports['order']
assert len(order) == 49 and not (set(order) & loaded)
done = set(loaded)
exports = {}
for n in order:
    item = imports['evidence'][n]
    checkpoint = R / item['checkpoint']
    assert sha(checkpoint) == item['checkpoint_sha256']
    receipt = json.loads(checkpoint.read_text())
    for pk, hk in [('log', 'kernel_log_sha256'), ('log', 'log_sha256'), ('target_log', 'target_log_sha256')]:
        if receipt.get(pk) and receipt.get(hk):
            path = R / receipt[pk]
            if not path.exists():
                path = R / 'verification' / receipt[pk]
            assert sha(path) == receipt[hk]
    for ext, identity in item['files'].items():
        assert sha(Path(identity['origin'])) == identity['sha256']
        assert sha(B / (n.lower() + ext)) == identity['sha256']
    source = R / 'hol-light' / (n.lower() + '.ml')
    assert sha(source) == item['files']['.ml']['sha256']
    info = subprocess.check_output(['ocamlobjinfo', str(B / (n.lower() + '.cmo'))], text=True)
    dependencies = set(info.split('Required globals:\n')[1].split('Uses unsafe features:')[0].split())
    dependencies.update(re.findall(r'^open ([A-Z][A-Za-z0-9_]*)\s*;;', source.read_text(), re.M))
    assert dependencies <= done, (n, dependencies - done)
    done.add(n)
    exports[n] = re.findall(r'"(SOURCE_[A-Z0-9_]+)",\1', source.read_text())
    assert exports[n]
assert sum(map(len, exports.values())) == 143
server_source = L / 'hol-forward-candidate-bootstrap-server.ml'
frozen = L / 'hol-forward-candidate-preflight.json'
facts = {
    'status': 'exact_sealed_preflight_passed',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'previous_checkpoint': str(previous.relative_to(R)), 'previous_checkpoint_sha256': sha(previous),
    'previous_parent_pid': 42205, 'previous_baseline_sha256': sha(old_baseline),
    'kernel_sha256': sha(B / 'kernel'), 'import_manifest': str(manifest.relative_to(R)),
    'import_manifest_sha256': sha(manifest), 'target_order': order, 'module_exports': exports,
    'dependency_receipts': imports['evidence'], 'baseline_units': sorted(loaded),
    'server_source': str(server_source.relative_to(R)), 'server_source_sha256': sha(server_source),
    'helper_source': str(Path(__file__).relative_to(R)), 'helper_source_sha256': sha(Path(__file__)),
    'resource_limits': {'timeout_seconds': 180, 'rss_kib': 1048576, 'minimum_available_kib': 2097152},
}
if sys.argv[1:] == ['preflight']:
    assert not frozen.exists()
    frozen.write_text(json.dumps(facts, indent=2) + '\n')
    print('PREFLIGHT PASSED: 49 exact sealed units / 143 exports; Forest42205 preserved')
    sys.exit(0)
assert sys.argv[1:] == ['run']
saved = json.loads(frozen.read_text())
for key in facts:
    if key != 'recorded_utc':
        assert facts[key] == saved[key], key
server = B / 'forward_candidate_server.ml'
assert not server.exists() and not (B / 'forward-candidate-server.pid').exists()
server.write_bytes(server_source.read_bytes())
stdlib = subprocess.check_output(['ocamlc', '-where'], text=True).strip()
subprocess.run(['ocamlc', '-g', '-I', stdlib + '/unix', '-c', str(server)], check=True)
log = B / 'forward-forest-debug.log'
offset = log.stat().st_size
started = time.monotonic()
seen = ''
peak = 0
with (B / 'forward-forest-queue').open('w') as out:
    out.write(' '.join([str(B / (n.lower() + '.cmo')) for n in order] + [str(server.with_suffix('.cmo'))]) + '\n')
while True:
    with log.open() as stream:
        stream.seek(offset)
        seen += stream.read()
        offset = stream.tell()
    if '[FORWARD FOREST READY]' in seen:
        break
    active = B / 'forward-forest-active.pid'
    if active.exists():
        try:
            pid = int(active.read_text())
            status = Path(f'/proc/{pid}/status').read_text()
            assert int(status.split('PPid:')[1].split()[0]) == 42205
            rss = int(status.split('VmRSS:')[1].split()[0])
            peak = max(peak, rss)
            available = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
            if rss > 1048576 or available < 2097152 or time.monotonic() - started > 180:
                os.kill(pid, signal.SIGTERM)
                seen += f'\n[FORWARD CANDIDATE GUARD STOP] rss={rss} available={available}\n'
                break
        except (FileNotFoundError, ProcessLookupError, IndexError):
            pass
    time.sleep(.15)
passed = '[FORWARD FOREST PASS]' in seen and '[FORWARD CANDIDATE SERVER STARTED]' in seen
elapsed = round(time.monotonic() - started, 2)
target_log = L / 'hol-forward-candidate-bootstrap-target.log'
assert not target_log.exists()
target_log.write_text(f'[FORWARD CANDIDATE BOOTSTRAP] elapsed={elapsed} peakKiB={peak} pass={passed}\n' + seen)
print(f'WARM child exited: passed={passed}, seconds={elapsed}, peakKiB={peak}', flush=True)
assert passed, 'Preserved unsuccessful warm attempt'
for _ in range(100):
    if (B / 'forward-candidate-server.pid').exists() and Path('/tmp/hol-forward-candidate-baseline-units.txt').exists():
        break
    time.sleep(.1)
newpid = int((B / 'forward-candidate-server.pid').read_text())
assert newpid != 42205 and Path(f'/proc/{newpid}').exists()
new_base = Path('/tmp/hol-forward-candidate-baseline-units.txt')
new_loaded = set(new_base.read_text().split())
assert done <= new_loaded
assert sha(old_baseline) == prior['baseline_sha256'] and Path('/proc/42205').exists()
for n, names in exports.items():
    for name in names:
        assert re.search(r'\[SOURCE [^\n]* VERIFIED\] ' + name + r'\n', seen), (n, name)
facts.update(status='passed', parent_pid=newpid, seconds=elapsed, peak_rss_kib=peak,
             baseline_units=sorted(new_loaded), baseline_sha256=sha(new_base),
             extension_count=49, theorem_count=143, frozen_preflight_sha256=sha(frozen),
             server_objects={e: sha(server.with_suffix(e)) for e in ['.ml', '.cmo', '.cmi']},
             target_log=str(target_log.relative_to(R)), target_log_sha256=sha(target_log),
             scope='Only exact previously sealed dependencies replayed; no experimental target or new theorem claim. Fresh original-name integrated replay remains required.')
checkpoint = L / 'hol-forward-candidate-bootstrap-checkpoint.json'
assert not checkpoint.exists()
checkpoint.write_text(json.dumps(facts, indent=2) + '\n')
print('SEALED', newpid, len(new_loaded), sha(checkpoint))
