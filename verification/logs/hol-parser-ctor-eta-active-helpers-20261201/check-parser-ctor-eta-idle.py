from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-ctor-eta');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-ctor-eta-warm-checkpoint.json'
assert sha(f)=='7376dded0a9f676a92358e22a0ae716f8ef7befafc2803cf0a3dc1383b7f8549'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==76218
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==12210420
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert sha(b/'kernel')==j['kernel_sha256']
assert sha(Path('/tmp/hol-decoder-ctor-eta-baseline-units.txt'))==j['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_ctor_eta_server'+ext))==j[key]
assert int((b/'decoder-ctor-eta-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-ctor-eta-active.pid').exists()
assert (b/'decoder-ctor-eta-debug.log').read_text().rstrip().endswith('[DECODER CTOR ETA DEBUG READY]')
print('PASS exact CtorEta76218 identity and idle boundary')
