"""Seal only the owned finite source/metadata review packet."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
O=C/'evidence/persistent-string-promotion-launch-source-v7/independent-review'
def raw(p):
 p=Path(p);assert p.is_relative_to(C) and p.resolve(strict=True)==p and p.stat().st_size<=16*2**20
 return p.read_bytes()
def digest(b):return hashlib.sha256(b).hexdigest()
def emit(name,value):
 p=O/name;b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':digest(b),'bytes':len(b)}
r=raw(O/'review.json');assert digest(r)=='c446fff70e7b4be74cf45a1a40e5e9f4a2d713be06075801caefbe5c42ecaa41'
d=json.loads(r)
for p,h in d['checked_files'].items():assert digest(raw(p))==h
names=['review.py','review.json','initial-inspection-tool-return.json','source-inspection-tool-returns.json','source-creation-tool-return.json','review-tool-return.json','prior-reuse-recomputation-tool-return.json','freeze.py']
assert sorted(p.name for p in O.iterdir())==sorted(names)
files={};sizes={}
for name in names:
 p=O/name;b=raw(p);files[str(p)]=digest(b);sizes[str(p)]=len(b)
manifest=emit('manifest.json',{'schema':'persistent_string_promotion_v7_candidate_independent_source_review_manifest_v1','review':{'path':str(O/'review.json'),'sha256':digest(r)},'file_count':len(files),'checked_files':files,'file_sizes':sizes,'input_metadata_pins':d['checked_files'],'input_metadata_count':len(d['checked_files']),'source_metadata_review_passed':True,'execution_authorization':False,'proof_acceptance':False,'origin_acceptance':False,'full_port_complete':False})
freeze=emit('freeze.json',{'schema':'persistent_string_promotion_v7_candidate_independent_source_review_freeze_v1','manifest':manifest,'review':{'path':str(O/'review.json'),'sha256':digest(r)},'author_manifest':d['author_manifest'],'author_freeze':d['author_freeze'],'source_metadata_review_passed':True,'check_count':d['check_count'],'checked_file_count':len(d['checked_files']),'exact_tool_return_chunks':['5c2911','0583b7','806df3'],'no_current_absence_or_runtime_admission':True,'execution_authorization':False,'proof_acceptance':False,'origin_acceptance':False,'full_port_complete':False})
print(json.dumps({'manifest':manifest,'freeze':freeze,'owned_files':len(files),'checked_metadata_pins':len(d['checked_files']),'source_metadata_review_passed':True,'full_port_complete':False},sort_keys=True))
