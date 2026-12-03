from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-fullfit');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-fullfit-warm-checkpoint.json'
assert sha(f)=='cd72d8847f56d724184d6c7a87cb23c8b66c5ff8ae75ba8c465ec4276f5e8895'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==63839
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==11521333
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_fullfit_server'+ext))==j[key]
assert int((b/'decoder-fullfit-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-fullfit-active.pid').exists()
assert (b/'decoder-fullfit-debug.log').read_text().rstrip().endswith('[DECODER FULLFIT DEBUG READY]')
print('PASS exact FullFit63839 identity and idle boundary')
