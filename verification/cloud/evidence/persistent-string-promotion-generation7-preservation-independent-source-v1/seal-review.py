"""Publish exact independent source review and freeze its finite evidence."""
import hashlib,json
from pathlib import Path
O=Path(__file__).parent;C=O.parents[1];P=C/'persistent-string-promotion-generation7-preservation-independent-source-review-v1.json';files={};sizes={}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);assert p.is_relative_to(C)and p.is_file()and not p.is_symlink()and p.stat().st_size<=32*2**20
 b=p.read_bytes();d=sha(b);assert h is None or h==d;files[str(p)]=d;sizes[str(p)]=len(b);return b
def save(p,v):p.open('xb').write((json.dumps(v,sort_keys=True,indent=2)+'\n').encode());return {'path':str(p),'sha256':sha(p.read_bytes())}
b=read(O/'review.json','a97d7afe23cecaefbb781e9beede2b5a53530cefbfabd85444dbc5f25f80b0fa');r=json.loads(b)
assert r['source_review_passed']is True and r['blocking_findings']==[]and r['checks_count']==2561 and r['actual_preservation_accepted']is r['proof_acceptance']is r['full_port_complete']is False
for p,h in r['checked_files'].items():read(p,h)
run=json.loads(read(O/'review-tool-return.json'));assert run['tool_result']['chunk_id']=='c80cd1'and run['tool_result']['exit_code']==0
P.open('xb').write(b);read(P,sha(b))
child=C/'evidence/persistent-string-promotion-generation7-preservation-independent-source-conservation-v1'
read(child/'manifest.json','7a667ad92bc12cecf491c1298ddc22dae1a8949c012d010a85df6b9d9bc46339');read(child/'freeze.json','9518404a32476a5f3e7e909c5b2fe4eae69bc41fd5e87cb98054ab2623604c5f')
for p in sorted(O.iterdir()):
 if p.is_file():read(p)
no={'actual_preservation_accepted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
manifest={'schema':'persistent_string_promotion_generation7_preservation_independent_source_manifest_v1','files':files,'file_sizes':sizes,'file_count':len(files),'total_bytes':sum(sizes.values()),'review':{'path':str(P),'sha256':sha(b)},'source_only':True,'native_payload_maps_dereferenced':False,**no};mr=save(O/'manifest.json',manifest)
fr=save(O/'freeze.json',{'schema':'persistent_string_promotion_generation7_preservation_independent_source_freeze_v1','manifest':mr,'review':manifest['review'],'checks':2561,'supplemental_conservation_checks':116,'source_review_passed':True,'blocking_findings':[],**no})
print(json.dumps({'review':manifest['review'],'manifest':mr,'freeze':fr,'files':len(files),'full_port_complete':False},sort_keys=True))
