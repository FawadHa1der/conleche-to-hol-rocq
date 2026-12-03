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
check('verification/logs/hol-decoder-graph-union10-warm-checkpoint.json','526a67298ece0b1229c3d41cfb348f0ae9f125b3ec269b9b38b1c61b6bbae652','decoder-graph-union10',63700,14358396,2748)
check('verification/logs/hol-decoder-graph-union09-warm-checkpoint.json','729dbd65c5951bed06f176dd02b3fca0ca3cd88884286c742dcc80f69d464281','decoder-graph-union09',59011,14307144,2712)
