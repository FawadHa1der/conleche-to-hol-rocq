"""Seal only the finite independent source issuance audit packet."""
import hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq')
C=R/'verification/cloud'
O=C/'evidence/persistent-string-promotion-v14-combined-source-issuance-independent-v1'
P=O/'contract-peer-v1'
def raw(p):
 p=Path(p);assert p.is_absolute()and p.is_relative_to(C)and p.suffix in {'.json','.py','.md','.txt'}
 s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024*1024
 with p.open('rb')as f:b=f.read(16*1024*1024+1)
 assert len(b)==s.st_size<=16*1024*1024
 return b
def pin(p):
 b=raw(p);return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def doc(p):return json.loads(raw(p))
def put(p,d):
 with p.open('x')as f:f.write(json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n')
assert pin(O/'review.draft02.py')=={'sha256':'65383d56e13a5857f3c6eb0e6af25cd0d6136dd0bd1c9044fb38d269208fbd60','bytes':20926}
assert pin(O/'review.json')=={'sha256':'dd1faa1c1ee8f0546c3a37a8ea5412889515a8a1b8bf0b95d0f6bc9e77d1d858','bytes':51730}
report=doc(O/'review.json');actual=doc(O/'review-tool-return.json')
assert report['source_issuance_review_passed']is True and report['blocking_findings']==[] and report['check_count']==403
assert report['root_checked_count']==901 and report['peer_checked_count']==900
assert report['canonical_root']['sha256']=='016f45ba49d0d52f9a37f38be1aec2abfd306eefe80a3af11d7546b9be7a1540'
assert report['canonical_peer']['sha256']=='84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010'
for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:assert report[k]is False
assert actual['chunk_id']=='7a4575'and actual['exit_code']==0
assert json.loads(actual['output'])['review_sha256']==pin(O/'review.json')['sha256']
assert len(report['authenticated_source_metadata'])==18
for p,d in report['authenticated_source_metadata'].items():assert pin(p)==d,p
selection=doc(O/'contract-peer-selection.json');assert set(selection)=={'review','manifest','freeze'}
for role,d in selection.items():
 assert set(d)=={'path','sha256'}and d['path']==str(P/(role+'.json'))and pin(d['path'])['sha256']==d['sha256']
assert selection['review']['sha256']=='1e4ae84ff79c463ce4788c48f4c907b85501dde2cfd7e4111093cec595071ff8'
peer_manifest=doc(P/'manifest.json')
peer_review=doc(P/'review.json')
assert peer_review['source_review_passed']is True and peer_review['blocking_findings']==[]and peer_review['check_count']==37
assert peer_review['selected_source']=={'path':str(O/'review.draft02.py'),**pin(O/'review.draft02.py')}
for k in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:assert peer_review[k]is False
peer_paths=raw(P/'commit-allowlist.txt').decode().splitlines()
assert len(peer_paths)==len(set(peer_paths))and all((R/p).parent==P for p in peer_paths)
assert set(peer_paths)==set(peer_manifest['own_added_file_allowlist'])
for p,d in peer_manifest['analysis_files'].items():assert pin(p)==d,p
own=['review.draft01.py','review.draft02.py','REPORT_TEMPLATE.json','CONTRACT.md','SOURCE_FINDINGS.md',
     'actual-schema-inspection-tool-return.json','actual-joins-inspection-tool-return.json','source-revision-tool-return.json',
     'parameters.json','CONTRACT_SELECTED.md','review.json','review-tool-return.json','README.md','seal.py',
     'contract-peer-selection.json','commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json']
paths=sorted([str((O/n).relative_to(R))for n in own]+peer_paths)
assert len(paths)==len(set(paths))
with (O/'commit-allowlist.txt').open('x')as f:f.write('\n'.join(paths)+'\n')
excluded={'manifest.json','freeze.json','seal-tool-return.json'}
manifest={
 'schema':'promotion_v14_combined_source_issuance_independent_manifest_v1',
 'selected_audit_source':{'path':str(O/'review.draft02.py'),**pin(O/'review.draft02.py')},
 'actual_source_issuance_review':{'path':str(O/'review.json'),**pin(O/'review.json')},
 'authenticated_source_metadata':report['authenticated_source_metadata'],
 'own_analysis_files':{str(O/n):pin(O/n)for n in own if n not in excluded},
 'independent_contract_packet':{str(R/p):pin(R/p)for p in peer_paths},
 'own_added_file_allowlist':paths,
 'scope':'Finite actual canonical source issuance and receipt joins only; no new900-source scan, MAT9 finalization, operational execution or proof acceptance.',
 'canonical_writes':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
put(O/'manifest.json',manifest)
put(O/'freeze.json',{
 'schema':'promotion_v14_combined_source_issuance_independent_freeze_v1',
 'manifest':{'path':str(O/'manifest.json'),**pin(O/'manifest.json')},
 'actual_source_issuance_review':{'path':str(O/'review.json'),**pin(O/'review.json')},
 'contract_peer_review':selection['review'],
 'canonical_writes':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'sealed':True,'allowlist_paths':len(paths),'manifest':pin(O/'manifest.json'),
 'freeze':pin(O/'freeze.json'),'allowlist':pin(O/'commit-allowlist.txt'),
 'runtime_admission':False,'full_port_complete':False},sort_keys=True))
