from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-table-types');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-table-types-warm-checkpoint.json'
assert sha(f)=='b024f495ee0a500aed01244a1bfb5761492b62c847a31b14c5b83e959b4fd592'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==81422
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==12515591
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert sha(b/'kernel')==j['kernel_sha256']
assert sha(Path('/tmp/hol-decoder-table-types-baseline-units.txt'))==j['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_table_types_server'+ext))==j[key]
assert int((b/'decoder-table-types-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-table-types-active.pid').exists()
assert (b/'decoder-table-types-debug.log').read_text().rstrip().endswith('[DECODER TABLE TYPES DEBUG READY]')
print('PASS exact TableTypes81422 identity and idle boundary')
