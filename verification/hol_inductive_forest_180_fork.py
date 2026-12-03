"""One approved 180-second target replay; retained Forest parent is unchanged."""
from pathlib import Path
import hashlib
import json
import os
import signal
import sys
import time

build = Path('/tmp/conleche-field-debug')
repo = Path('/work/port')
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
manifest_path = repo / 'verification/logs/hol-fitted-candidate-call-imports.json'
assert sha(manifest_path) == '743343b29627ac3bea9d548516eb18854f84c35a51a5fb8f54069daa1d8aef33'
manifest = json.loads(manifest_path.read_text())
assert sha(repo / manifest['baseline']) == manifest['baseline_sha256']
for unit, evidence in manifest['evidence'].items():
    checkpoint = repo / evidence['checkpoint']
    assert sha(checkpoint) == evidence['checkpoint_sha256']
    receipt = json.loads(checkpoint.read_text())
    for path_key, hash_key in [('log', 'kernel_log_sha256'), ('log', 'log_sha256'),
                               ('target_log', 'target_log_sha256')]:
        if receipt.get(path_key) and receipt.get(hash_key):
            receipt_log = repo / receipt[path_key]
            if not receipt_log.exists():
                receipt_log = repo / 'verification' / receipt[path_key]
            assert sha(receipt_log) == receipt[hash_key]
    for extension, identity in evidence['files'].items():
        assert sha(Path(identity['origin'])) == identity['sha256']
        assert sha(build / (unit.lower() + extension)) == identity['sha256']
    assert sha(repo / 'hol-light' / (unit.lower() + '.ml')) == evidence['files']['.ml']['sha256']
log = build / 'forward-forest-debug.log'
parent = int((build / 'forward-forest-server.pid').read_text())
assert parent == 42205
assert Path(f'/proc/{parent}').exists()
assert not (build / 'forward-forest-active.pid').exists()
offset = log.stat().st_size
started = time.monotonic()
seen = ''
peak = 0
with (build / 'forward-forest-queue').open('w') as stream:
    stream.write(' '.join(str(build / (name.lower() + '.cmo')) for name in sys.argv[1:]) + '\n')
while True:
    with log.open() as stream:
        stream.seek(offset)
        seen += stream.read()
        offset = stream.tell()
    if '[FORWARD FOREST READY]' in seen:
        break
    active = build / 'forward-forest-active.pid'
    if active.exists():
        try:
            pid = int(active.read_text())
            status = Path(f'/proc/{pid}/status').read_text()
            assert int(status.split('PPid:')[1].split()[0]) == parent
            rss = int(status.split('VmRSS:')[1].split()[0])
            peak = max(peak, rss)
            available = int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])
            if rss > 1048576 or available < 2097152 or time.monotonic() - started > 180:
                os.kill(pid, signal.SIGTERM)
                seen += f'\n[FORWARD FOREST GUARD STOP] rss={rss} available={available}\n'
                break
        except (FileNotFoundError, ProcessLookupError, IndexError):
            pass
    time.sleep(.15)
print('[FORWARD FOREST TARGETS] ' + ' '.join(sys.argv[1:]) +
      f' elapsed={time.monotonic() - started:.2f} peakKiB={peak}')
print(seen)
sys.exit(0 if '[FORWARD FOREST PASS]' in seen else 1)
