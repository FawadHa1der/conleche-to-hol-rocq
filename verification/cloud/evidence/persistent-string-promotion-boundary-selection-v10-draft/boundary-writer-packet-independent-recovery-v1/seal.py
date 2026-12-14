"""Freeze independent source-only review and its preserved harness failures."""
import hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');O=Path(__file__).parent
checked={};sizes={}
def read(p,h=None):
 p=Path(p);assert p.is_file()and not p.is_symlink();b=p.read_bytes();assert len(b)<=16*2**20
 sha=hashlib.sha256(b).hexdigest();assert h is None or sha==h,(str(p),h,sha)
 assert str(p)not in checked or checked[str(p)]==sha;checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def save(p,d):
 raw=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
assert sys.flags.isolated and sys.dont_write_bytecode
review=json.loads(read(O/'review.json','373a51ffacaf2c9dd8ae5aeb22356d123eb4c1a57f3514f3a8bd0760ea8ad5d2'))
assert review['source_review_passed']is True and review['blocking_findings']==[]and review['check_count']==1319 and len(review['semantic_rejections'])==40
assert review['full_port_complete']is review['proof_acceptance']is review['execution_authorization']is False
for p,h in review['checked_files'].items():read(p,h)
old=review['reused_unfinished_independent_checker'];read(old['path'],old['sha256'])
collection=json.loads(read(O/'tool-collection.json'))
assert collection['start']['result']['session_id']==56158 and collection['start']['result']['chunk_id']=='668a51'
terminal=collection['collections'][0]['result'];assert len(collection['collections'])==1 and terminal['exit_code']==0 and terminal['chunk_id']=='403ebb'
result=json.loads(terminal['output']);assert result['sha256']=='373a51ffacaf2c9dd8ae5aeb22356d123eb4c1a57f3514f3a8bd0760ea8ad5d2'
assert result['checks']==1319 and result['semantic_rejections']==40 and result['runtime_main_executed']is result['held_buffers_written']is False
for p in sorted(O.iterdir()):assert p.is_file()and not p.is_symlink();read(p)
manifest=save(O/'manifest.json',{'schema':'promotion_v13_boundary_writer_packet_independent_recovery_manifest_v1','source':review['source'],'files':dict(sorted(checked.items())),'sizes':dict(sorted(sizes.items())),'file_count':len(checked),'source_metadata_bytes':sum(sizes.values()),'proof_acceptance':False,'full_port_complete':False})
freeze=save(O/'freeze.json',{'schema':'promotion_v13_boundary_writer_packet_independent_recovery_freeze_v1','manifest':manifest,'review':{'path':str(O/'review.json'),'sha256':checked[str(O/'review.json')]},'source':review['source'],'source_review_passed':True,'check_count':1319,'semantic_rejections':40,'generated_runtime_buffers_written':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths=sorted({str(p.relative_to(R))for p in O.iterdir()if p.is_file()}|{str(Path(old['path']).relative_to(R)),str((O/'commit-allowlist.txt').relative_to(R))})
with(O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
print(json.dumps({'manifest':manifest,'freeze':freeze,'checked_source_metadata_files':len(checked),'finite_commit_paths':len(paths),'source_review_passed':True,'full_port_complete':False},sort_keys=True))
