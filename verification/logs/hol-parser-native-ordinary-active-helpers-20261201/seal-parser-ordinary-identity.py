from pathlib import Path
import hashlib,json,subprocess
r=Path('/work/port');b=Path('/tmp/conleche-field-debug');d=Path('/tmp/conleche-decoder-ordinary');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
subprocess.run(['python3','/tmp/check-parser-ctors-idle.py'],check=True)
p=r/'verification/logs/hol-decoder-ordinary-warm-checkpoint.json';j=json.loads(p.read_text());assert 'parent_identity'not in j
assert j['bootstrap_checkpoint_sha256']=='fb95abe1da2999c39671e4ef9a1e74331e720c46cf3a8533c76ad24e09d5b187'
assert j['preflight_sha256']=='4f767cc90d8f36b6d427b3e1e40ce316444744f473df1532a1bf04dcaff0c0ad'
pid=j['parent_pid'];proc=Path('/proc')/str(pid);stat=(proc/'stat').read_text().rsplit(')',1)[1].split();cmd=(proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()
assert cmd=='ocamlrun /tmp/conleche-field-debug/kernel '
assert int((b/'decoder-ordinary-server.pid').read_text())==pid
assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())
assert not(b/'decoder-ordinary-active.pid').exists()
assert (b/'decoder-ordinary-debug.log').read_text().rstrip().endswith('[DECODER ORDINARY DEBUG READY]')
assert sha(r/j['log'])==j['log_sha256']
for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256')]:assert sha(d/('decoder_ordinary_server'+ext))==j[key]
ident={'pid':pid,'start_ticks':int(stat[19]),'command':cmd,'rss_kib':int((proc/'status').read_text().split('VmRSS:')[1].split()[0]),'server_interface_sha256':sha(d/'decoder_ordinary_server.cmi')}
ip=r/'verification/logs/hol-decoder-ordinary-identity.json';assert not ip.exists();ip.write_text(json.dumps(ident,indent=2)+'\n')
j['server_interface_sha256']=ident['server_interface_sha256'];j['parent_identity']=ident;j['parent_identity_receipt']=str(ip.relative_to(r));j['parent_identity_receipt_sha256']=sha(ip)
j['helper_sha256']={}
for helper,expected in [('hol-decoder-ordinary-preflight.py','ea8e9261581b7ae7f42d1efcd6f270ca87f6477b6b0538baca5136e3816b0a3d'),('hol-decoder-ordinary-warm.py','6cd4269f5cce7c57943691c1937c42b5383b35751852823c6b76a4fb19cc753a')]:
 q=r/'verification/logs'/helper;assert sha(q)==expected;j['helper_sha256'][str(q.relative_to(r))]=expected
q=r/'verification/logs/hol-decoder-ordinary-preflight.json';assert sha(q)==j['preflight_sha256'];j['preserved_preflight']=str(q.relative_to(r));p.write_text(json.dumps(j,indent=2)+'\n')
print('SEALED ordinary identity',json.dumps(ident),'checkpoint_sha256',sha(p),flush=True)
