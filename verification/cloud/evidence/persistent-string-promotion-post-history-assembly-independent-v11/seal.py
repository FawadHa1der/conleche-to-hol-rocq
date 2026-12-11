"""Seal source-only review; never dispatch the assembler."""
import datetime,hashlib,json
from pathlib import Path
H=Path(__file__).parent;A=H.parent/'persistent-string-promotion-post-history-assembly-source-v11';checked={}
def read(p,h=None):
 p=Path(p);assert p.suffix in ('.json','.py','.txt','.md');b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,(p,d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def save(p,d):
 b=(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
review=doc(H/'review.json','7b0f7e7f3a5fbb8b78b85cec158e9b23da8e7dfafbdc42795402e80a5287e9be')
assert review['source_review_passed']is True and review['check_count']==42 and review['fictional_rejection_checks']==17 and review['blocking_findings']==[]
for p,h in review['checked_files'].items():read(p,h)
result=doc(H/'review-tool-collection.json');assert result['tool_result']['chunk_id']=='96ca1d'and result['tool_result']['exit_code']==0 and 'session_id'not in result['tool_result']
assert json.loads(result['tool_result']['output'])['sha256']==checked[str(H/'review.json')]
m=doc(A/'manifest.json','bc4a82c27370beb1064600361a97a191fbc2489a7a36fb6b05fd1b474263707f');f=doc(A/'freeze.json','faa137dbf05485608674e5c206a96e75bbec8fcfe6a2524ed08062f5cf93d0c4')
assert m['file_count']==len(m['checked_files'])==7 and len(m['checked_metadata_files'])==130
for p,h in m['checked_files'].items():read(p,h)
for p,h in m['checked_metadata_files'].items():read(p,h)
fc=doc(A/'freeze-tool-collection.json','eb05772b4f68202a63d51ba7a13c22a5335d3a66d4b1dd25cb8ea3c1eb8eae4f');assert fc['tool_result']['chunk_id']=='0421f9'and fc['tool_result']['exit_code']==0 and fc['actual_root_history_issued']is False
assert f['source']==review['source']and f['command_template']==review['command_template']and f['manifest']['sha256']==checked[str(A/'manifest.json')]
read(Path(__file__))
manifest=save(H/'manifest.json',{'schema':'persistent_string_promotion_v11_history_assembly_independent_source_manifest_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'independent_checks':42,'author_freeze':{'path':str(A/'freeze.json'),'sha256':checked[str(A/'freeze.json')]},'source_review':{'path':str(H/'review.json'),'sha256':checked[str(H/'review.json')]},'actual_root_history_issued':False,'runtime_payload_maps_dereferenced':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(H/'freeze.json',{'schema':'persistent_string_promotion_v11_history_assembly_independent_source_freeze_v1','manifest':manifest,'review':{'path':str(H/'review.json'),'sha256':checked[str(H/'review.json')]},'author_freeze':{'path':str(A/'freeze.json'),'sha256':checked[str(A/'freeze.json')]},'independent_checks':42,'actual_root_history_issued':False,'destination_probed_or_created':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'checks':42,'checked_files':len(checked),'actual_root_history_issued':False,'full_port_complete':False},sort_keys=True))
