from pathlib import Path
import hashlib,json
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-graph-choice');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=r/'verification/logs/hol-decoder-graph-choice-warm-checkpoint.json'
assert sha(f)=='f6954cebcfd73129a99c36d2f533491772bece60f9b449f478a639cd37616889'
j=json.loads(f.read_text());pid=j['parent_pid'];assert pid==7771
saved=j['parent_identity'];p=Path('/proc')/str(pid);stat=(p/'stat').read_text().rsplit(')',1)[1].split()
assert int(stat[19])==saved['start_ticks']==13663469
assert (p/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert sha(b/'kernel')==j['kernel_sha256']
assert sha(Path('/tmp/hol-decoder-graph-choice-baseline-units.txt'))==j['baseline_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:
 assert sha(d/('decoder_graph_choice_server'+ext))==j[key]
assert int((b/'decoder-graph-choice-server.pid').read_text())==pid
assert not (p/'task'/str(pid)/'children').read_text().strip()
assert not (b/'decoder-graph-choice-active.pid').exists()
assert (b/'decoder-graph-choice-debug.log').read_text().rstrip().endswith('[DECODER GRAPH CHOICE DEBUG READY]')
print('PASS exact GraphChoice7771 identity and idle boundary')
