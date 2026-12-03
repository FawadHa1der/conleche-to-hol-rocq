from pathlib import Path
import json,hashlib,sys
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cp=r/'verification/logs/hol-decoder-projection-typing-warm-checkpoint.json';assert sha(cp)==sys.argv[1]
j=json.loads(cp.read_text());pid=j['parent_pid'];proc=Path('/proc')/str(pid);ident=j['parent_identity']
assert int((proc/'stat').read_text().rsplit(')',1)[1].split()[19])==ident['start_ticks']
assert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==ident['command']
assert ident['pid']==pid and int((b/'decoder-projection-typing-server.pid').read_text())==pid
assert sha(r/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
assert json.loads((r/j['parent_identity_receipt']).read_text())==ident
assert sha(b/'kernel')==j['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
bp=Path('/tmp/hol-decoder-projection-typing-baseline-units.txt');assert sha(bp)==j['baseline_sha256'];assert set(bp.read_text().split())==set(j['baseline_units'])
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-projection-typing')/('decoder_projection_typing_server'+ext))==j[key]
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir());assert not(b/'decoder-projection-typing-active.pid').exists()
assert '[DECODER PROJECTION TYPING DEBUG READY]'in(b/'decoder-projection-typing-debug.log').read_text()
boot=r/j['bootstrap_checkpoint'];assert sha(boot)==j['bootstrap_checkpoint_sha256']=='8b35266a085533b68528b18530ac0c99afb49cbfb97562930470bb1d04ed3463';old=json.loads(boot.read_text());op=Path('/proc')/str(old['parent_pid'])
assert int((op/'stat').read_text().rsplit(')',1)[1].split()[19])==old['parent_identity']['start_ticks']
assert (op/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==old['parent_identity']['command']
assert all(not(t/'children').read_text().strip()for t in(op/'task').iterdir());assert not(b/'decoder-projection-inputs-active.pid').exists()
for e in j['source_receipts']:
 for k in ['source','object','interface']:assert sha(Path(e[k]))==e[k+'_sha256']
for p in [65087,63839,57422,56082,69332,76218,81422,88678,94536,7771,68392]:assert Path('/proc/'+str(p)).exists()
print('PASS exact ProjectionTyping',pid,'start',ident['start_ticks'],'units',len(j['baseline_units']),'and old ProjectionInputs actual exit/idle')
