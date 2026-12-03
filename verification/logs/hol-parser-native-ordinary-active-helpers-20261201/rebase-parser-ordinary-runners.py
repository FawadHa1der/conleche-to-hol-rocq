from pathlib import Path
import hashlib,json
r=Path('port');cp=r/'verification/logs/hol-decoder-ordinary-warm-checkpoint.json';j=json.loads(cp.read_text());assert 'parent_identity'in j;sha=hashlib.sha256(cp.read_bytes()).hexdigest();assert j['preflight_sha256']=='4f767cc90d8f36b6d427b3e1e40ce316444744f473df1532a1bf04dcaff0c0ad'
cs=['container-history-construct0'+str(i)for i in range(4,9)]+['container-history-block0'+str(i)for i in range(1,5)]+['container-history-static-companions','container-history-complete-constructors','container-history-full-axiom','container-history-full-basis','container-history-recursive-inputs','table-graded-transfer','projection-lift-reading']
for c in cs:
 p=Path('/tmp')/('hol-'+c+'-run.py');s=p.read_text();assert 'decoder-ctors'in s;s=s.replace('decoder-ctors','decoder-ordinary').replace('DECODER CTORS','DECODER ORDINARY')
 marker="assert Path('/proc/'+str(bootstrap['parent_pid'])+'/status').exists(),'Retained history parent is not live'";assert marker in s
 exact="\nassert sha(boot)=="+repr(sha)+"\nsaved=bootstrap['parent_identity'];proc=Path('/proc')/str(bootstrap['parent_pid']);stat=(proc/'stat').read_text().rsplit(')',1)[1].split()\nassert int(stat[19])==saved['start_ticks']\nassert (proc/'cmdline').read_bytes().replace(bytes([0]),b' ').decode()==saved['command']\nassert sha(r/bootstrap['parent_identity_receipt'])==bootstrap['parent_identity_receipt_sha256']\nfor ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp/conleche-decoder-ordinary')/('decoder_ordinary_server'+ext))==bootstrap[key]\n"
 s=s.replace(marker,marker+exact)
 needle="with(b/'decoder-ordinary-queue').open('w')";assert needle in s
 checks="assert all(not(t/'children').read_text().strip()for t in(proc/'task').iterdir())\nassert not(b/'decoder-ordinary-active.pid').exists()\nassert int(Path('/proc/meminfo').read_text().split('MemAvailable:')[1].split()[0])>=2097152,'Prelaunch memory floor'\n"
 s=s.replace(needle,checks+needle);p.write_text(s);print('REBASED',c)
p=Path('/tmp/check-parser-ctors-idle.py');s=p.read_text().replace('decoder-ctors','decoder-ordinary').replace('decoder_ctors','decoder_ordinary').replace('DECODER CTORS','DECODER ORDINARY').replace('fb95abe1da2999c39671e4ef9a1e74331e720c46cf3a8533c76ad24e09d5b187',sha).replace('65087',str(j['parent_pid'])).replace('11587454',str(j['parent_identity']['start_ticks'])).replace('Ctors','Ordinary');Path('/tmp/check-parser-ordinary-idle.py').write_text(s)
print('ORDINARY CHECKPOINT',sha,'parent',j['parent_pid'])
