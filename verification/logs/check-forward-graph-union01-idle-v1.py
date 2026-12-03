from pathlib import Path
import json,hashlib
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cp=R/'verification/logs/hol-decoder-graph-union01-warm-checkpoint.json';assert sha(cp)=='f2302d59ce07ab8e40effe45da82091dc67c1c28d03d8747d9387e3778e78e06'
j=json.loads(cp.read_text());p=Path('/proc')/str(j['parent_pid']);assert j['parent_pid']==10037
assert int((B/'decoder-graph-union01-server.pid').read_text())==j['parent_pid']
assert int((p/'stat').read_text().rsplit(')',1)[1].split()[19])==j['parent_identity']['start_ticks']
assert (p/'cmdline').read_bytes().replace(b'\0',b' ').decode()==j['parent_identity']['command']
assert sha(R/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert sha(B/'kernel')==j['kernel_sha256']
assert sha(Path('/tmp/hol-decoder-graph-union01-baseline-units.txt'))==j['baseline_sha256']
assert len(j['baseline_units'])==2355
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-graph-union01')/('decoder_graph_union01_server'+ext))==j[key]
assert all(not(t/'children').read_text().strip() for t in(p/'task').iterdir())
assert not(B/'decoder-graph-union01-active.pid').exists()
assert (B/'decoder-graph-union01-debug.log').read_text().rstrip().endswith('[DECODER GRAPH UNION01 DEBUG READY]')
old=Path('/proc/7771');assert int((old/'stat').read_text().rsplit(')',1)[1].split()[19])==13663469
assert all(not(t/'children').read_text().strip()for t in(old/'task').iterdir());assert not(B/'decoder-graph-choice-active.pid').exists()
print('ACTUAL CLEAR UNION01',j['parent_pid'],j['parent_identity']['start_ticks'],len(j['baseline_units']))
