from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-ctors');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-ctors-warm-checkpoint.json'
assert sha(f)=='fb95abe1da2999c39671e4ef9a1e74331e720c46cf3a8533c76ad24e09d5b187'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==65087
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==11587454
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_ctors_server'+ext))==j[key]
assert int((b/'decoder-ctors-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-ctors-active.pid').exists()
assert (b/'decoder-ctors-debug.log').read_text().rstrip().endswith('[DECODER CTORS DEBUG READY]')
print('PASS exact Ctors65087 identity and idle boundary')
