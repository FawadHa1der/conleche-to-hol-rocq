from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-ordinary');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-ordinary-warm-checkpoint.json'
assert sha(f)=='1abb8f0b1d3c96b4a44f593072ae35ba72ac19cbc1231b74206f2f35387485a5'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==69332
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==11837829
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_ordinary_server'+ext))==j[key]
assert int((b/'decoder-ordinary-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-ordinary-active.pid').exists()
assert (b/'decoder-ordinary-debug.log').read_text().rstrip().endswith('[DECODER ORDINARY DEBUG READY]')
print('PASS exact Ordinary69332 identity and idle boundary')
