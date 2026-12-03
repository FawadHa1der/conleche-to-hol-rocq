from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-ctor-complete');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-ctor-complete-warm-checkpoint.json'
assert sha(f)=='1b1b38d9cd19ca072dc66d542bfa8dbb50e48215660f6f22506650197e609283'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==94536
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==13466768
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert sha(b/'kernel')==j['kernel_sha256']
assert sha(Path('/tmp/hol-decoder-ctor-complete-baseline-units.txt'))==j['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_ctor_complete_server'+ext))==j[key]
assert int((b/'decoder-ctor-complete-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-ctor-complete-active.pid').exists()
assert (b/'decoder-ctor-complete-debug.log').read_text().rstrip().endswith('[DECODER CTOR COMPLETE DEBUG READY]')
print('PASS exact CtorComplete94536 identity and idle boundary')
