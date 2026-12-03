"""Copy exactly32 pinned CMI files out of the stopped historical container.

No container start/exec, compiler, objinfo, HOL initializer or process signal.
All32 files are signature-only inputs; no additional runtime initializer is admitted.
No runtime globals are admitted by recovery.
"""
from pathlib import Path
import datetime, fcntl, hashlib, json, subprocess, time, traceback

R = Path(__file__).resolve().parents[3]
L = R / 'port/verification/logs'
M = L / 'hol-native-dynamic-restore-stage2-signature-closure-recovery-v6.json'
OUT = L / 'hol-native-dynamic-restore-stage2-signature-closure-recovery-actual-v6.json'
CONTAINER = '4486e19922cb075ed3b3de9d28d0ee93caf0e6b16355897862dc530a59f46b0a'
DOCKER = '/usr/local/bin/docker'

def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        fcntl.fcntl(stream.fileno(), 48, 1)
        for chunk in iter(lambda: stream.read(65536), b''):
            h.update(chunk)
    return h.hexdigest()

def state():
    raw = subprocess.check_output([DOCKER, 'inspect', '--format', '{{json .State}}', CONTAINER], text=True, timeout=15)
    result = json.loads(raw)
    assert result['Status'] == 'exited' and not result['Running'] and result['Pid'] == 0, result
    return result

assert sha(M) == '13bc059a6be3dfe99864a88d7bcc01201868dd6f32bfbd0869a68680c0cf4471'
manifest = json.loads(M.read_text())
for pin in manifest['pins']:
    assert sha(pin['path']) == pin['sha256'], pin['path']
recovery = manifest['recovery']
entries = recovery['files']
assert len(entries) == recovery['expected_count'] == 32
destination = Path(recovery['directory'])
assert destination == R / '.proof-native/hol-restoration-v1/dynamic-restore-stage2-signature-closure-original-v6'
assert not destination.exists() and not OUT.exists()
assert len({Path(row['proposed_local_path']).name for row in entries}) == 32
before = state()
destination.mkdir()
records = []
error = None
started = time.monotonic()
try:
    for row in entries:
        original = Path(row['historical_path'])
        assert original.parent == Path('/tmp/conleche-field-debug') and original.suffix == '.cmi'
        target = destination / Path(row['proposed_local_path']).name
        assert target.parent == destination and str(target) == row['proposed_local_path']
        assert sha(row['current_source']) == row['current_source_sha256'] == row['historical_source']['sha256']
        result = subprocess.run([DOCKER, 'cp', CONTAINER + ':' + str(original), str(target)], capture_output=True, text=True, timeout=30)
        assert result.returncode == 0, (row['unit'], result.returncode, result.stderr)
        assert target.is_file() and not target.is_symlink()
        digest = sha(target)
        assert digest == row['expected_original_sha256'], (row['unit'], digest)
        records.append(dict(unit=row['unit'], historical_path=str(original), path=str(target), sha256=digest,
                            bytes=target.stat().st_size, historical_expected_self_crc=row['historical_expected_self_crc'],
                            copy_exit_code=result.returncode, copy_stdout=result.stdout, copy_stderr=result.stderr))
        if len(records) % 25 == 0:
            print(json.dumps(dict(exact_original_interfaces_copied=len(records))), flush=True)
    assert {p.name for p in destination.iterdir()} == {Path(row['proposed_local_path']).name for row in entries}
except BaseException:
    error = traceback.format_exc()
after = state()
assert before == after
receipt = dict(status='exact32_original_interfaces_copied_not_yet_independently_reviewed' if error is None else 'incomplete_original_interface_copy',
               recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
               manifest=dict(path=str(M), sha256=sha(M)), helper=dict(path=str(Path(__file__).resolve()), sha256=sha(__file__)),
               container=CONTAINER, container_state_before=before, container_state_after=after,
               elapsed_seconds=round(time.monotonic()-started, 3), files=records, count=len(records),
               byte_total=sum(row['bytes'] for row in records), exception=error,
               no_container_start_or_exec=True, no_compiler_objinfo_proof_fifo_signal_or_parent_mutation=True,
               no_new_runtime_initializer_admission=True, fresh_objinfo_not_run=True,
               full_port_complete=False)
OUT.write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(dict(receipt=str(OUT), sha256=sha(OUT), count=len(records), exception=error)), flush=True)
assert error is None and len(records) == 32
