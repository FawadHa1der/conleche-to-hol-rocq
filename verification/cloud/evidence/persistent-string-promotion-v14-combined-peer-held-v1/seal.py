"""Seal the finite held-source audit; never expand900 into runtime admission."""
import hashlib
import json
import stat
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
O = R/'verification/cloud/evidence/persistent-string-promotion-v14-combined-peer-held-v1'
P = O/'independent-v1'

def read(p):
    p = Path(p)
    assert p.is_absolute() and p.is_relative_to(R/'verification/cloud')
    assert p.suffix in {'.json','.py','.md','.txt'}
    s = p.lstat()
    assert stat.S_ISREG(s.st_mode) and s.st_nlink == 1 and s.st_size <= 16*1024*1024
    b = p.read_bytes()
    assert len(b) == s.st_size
    return b

def pin(p):
    b = read(p)
    return {'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}

def doc(p):
    return json.loads(read(p))

def put(p,d):
    with p.open('x') as f:
        f.write(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n')

held=doc(O/'combined-peer.held.json')
assert pin(O/'combined-peer.held.json')=={'sha256':'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010','bytes':138114}
assert pin(O/'source-hash-inventory.json')=={'sha256':'899fcf1c94d13b94b0682beba3b1c362020abe012bba698b15f1506386903ce4','bytes':159820}
assert len(held)==12 and len(held['checked_files'])==900 and len(held['offline_source_review_provenance'])==16
assert held['source_review_passed'] is True and held['blocking_findings']==[]
for key in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:
    assert held[key] is False
assert doc(O/'provenance.json')==held['offline_source_review_provenance']
for ref in held['offline_source_review_provenance'].values():
    assert set(ref)=={'path','sha256'} and pin(ref['path'])['sha256']==ref['sha256']
actual=doc(O/'source-review-tool-return.json')
assert actual['chunk_id']=='966888' and actual['exit_code']==0
stdout=json.loads(actual['output'])
assert stdout['held_peer']['sha256']==pin(O/'combined-peer.held.json')['sha256']
assert stdout['source_inventory']['sha256']==pin(O/'source-hash-inventory.json')['sha256']
assert stdout['checked_files']==900 and stdout['source_bytes']==31172420 and stdout['current_modules']==694

# The selected independent descriptors are supplied by a separate finite file;
# it is authored only after that reviewer reports its final immutable seals.
selection=doc(O/'independent-selection.json')
assert set(selection)=={'review','manifest','freeze'}
for role,ref in selection.items():
    assert ref['path']==str(P/(role+'.json'))
    assert set(ref)=={'path','sha256'} and pin(ref['path'])['sha256']==ref['sha256']
peer_manifest=doc(P/'manifest.json')
peer_review=doc(P/'review.json')
assert peer_review['source_review_passed'] is True and peer_review['blocking_findings']==[]
assert peer_review['selected_held_peer']=={'path':str(O/'combined-peer.held.json'),**pin(O/'combined-peer.held.json')}
assert peer_review['check_count']==123 and peer_review['known_runtime_checked_map_count']==900
for key in ['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:
    assert peer_review[key] is False
peer_paths=read(P/'commit-allowlist.txt').decode().splitlines()
assert peer_paths and len(peer_paths)==len(set(peer_paths))
assert all((R/p).parent==P for p in peer_paths)
assert set(peer_paths)==set(peer_manifest['own_added_file_allowlist'])
for p,expected in peer_manifest['analysis_files'].items():
    assert pin(p)==expected

own=['review_sources.py','INSPECTION_FAILURES.md','inspection-attempt02-tool-return.json',
     'inspection-attempt03-tool-return.json','concrete-seal-read-tool-return.json',
     'source-review-tool-return.json','README.md','combined-peer.held.json',
     'source-hash-inventory.json','provenance.json','seal.py','independent-selection.json',
     'commit-allowlist.txt','manifest.json','freeze.json','seal-tool-return.json']
paths=sorted([str((O/n).relative_to(R)) for n in own]+peer_paths)
assert len(paths)==len(set(paths))
with (O/'commit-allowlist.txt').open('x') as f:f.write('\n'.join(paths)+'\n')
excluded={'manifest.json','freeze.json','seal-tool-return.json'}
manifest={
    'schema':'promotion_v14_combined_peer_held_source_manifest_v1',
    'held_canonical_peer':{'path':str(O/'combined-peer.held.json'),**pin(O/'combined-peer.held.json')},
    'bounded_source_inventory':{'path':str(O/'source-hash-inventory.json'),**pin(O/'source-hash-inventory.json')},
    'offline_source_review_provenance':held['offline_source_review_provenance'],
    'own_analysis_files':{str(O/n):pin(O/n) for n in own if n not in excluded},
    'independent_finite_packet':{str(R/p):pin(R/p) for p in peer_paths},
    'own_added_file_allowlist':paths,
    'canonical_target_writes':False,'execution_authorization':False,
    'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,
    'scope':'Held combined source-only peer and finite review provenance; no canonical placement, root issuance, MAT9 clearance, capture, full U fit or proof acceptance.'}
put(O/'manifest.json',manifest)
put(O/'freeze.json',{
    'schema':'promotion_v14_combined_peer_held_source_freeze_v1',
    'held_canonical_peer':{'path':str(O/'combined-peer.held.json'),**pin(O/'combined-peer.held.json')},
    'manifest':{'path':str(O/'manifest.json'),**pin(O/'manifest.json')},
    'independent_review':selection['review'],
    'canonical_target_writes':False,'execution_authorization':False,
    'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'sealed':True,'allowlist_paths':len(paths),
    'manifest':pin(O/'manifest.json'),'freeze':pin(O/'freeze.json'),
    'allowlist':pin(O/'commit-allowlist.txt'),'canonical_target_writes':False,
    'runtime_admission':False,'full_port_complete':False},sort_keys=True))
