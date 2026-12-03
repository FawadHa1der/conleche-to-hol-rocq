from pathlib import Path
import hashlib,json
R=Path('/work/port');B=Path('/tmp/conleche-field-debug');sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def check(path,expected_hash,slug,pid,start,count):
 cp=R/path;assert sha(cp)==expected_hash;j=json.loads(cp.read_text());assert j['parent_pid']==pid
 p=Path('/proc')/str(pid);stem=slug.replace('-','_')
 assert int((B/(slug+'-server.pid')).read_text())==pid
 assert int((p/'stat').read_text().rsplit(')',1)[1].split()[19])==start==j['parent_identity']['start_ticks']
 assert (p/'cmdline').read_bytes().replace(b'\0',b' ').decode()==j['parent_identity']['command']
 assert sha(R/j['parent_identity_receipt'])==j['parent_identity_receipt_sha256']
 assert sha(B/'kernel')==j['kernel_sha256']=='079641fe41cd375920322b3982319a0b82a48f9b028397952d0d828311d8635f'
 bf=Path('/tmp')/('hol-'+slug+'-baseline-units.txt');assert sha(bf)==j['baseline_sha256'];assert set(bf.read_text().split())==set(j['baseline_units']);assert len(j['baseline_units'])==count
 for ext,key in [('.ml','server_source_sha256'),('.cmo','server_object_sha256'),('.cmi','server_interface_sha256')]:assert sha(Path('/tmp')/('conleche-'+slug)/(stem+'_server'+ext))==j[key]
 assert all(not(t/'children').read_text().strip()for t in(p/'task').iterdir());assert not(B/(slug+'-active.pid')).exists()
 marker='['+slug.replace('-',' ').upper()+' DEBUG READY]';assert (B/(slug+'-debug.log')).read_text().rstrip().endswith(marker)
 print('ACTUAL CLEAR',slug,pid,start,count)
check('verification/logs/hol-decoder-graph-union14b2-warm-checkpoint.json','d4eb05709917141a23077c474c883eec09c32ce765dd3268f235dfbe2e4509ae','decoder-graph-union14b2',7162,14787857,2824)
check('verification/logs/hol-decoder-graph-union14b1-warm-checkpoint.json','1304d97762ab2149a4e063d8b801409035183920f402d48ad5a09689cc0aa41c','decoder-graph-union14b1',1117,14740126,2822)
