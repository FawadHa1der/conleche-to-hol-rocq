"""Root source review and exclusive issuer/confirmer placement; no issuance."""
import copy,datetime,hashlib,json,os
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
A=E/'persistent-string-promotion-v13-next-selection-source-v1/issuer-retarget-source-v1'
P=A.parent/'issuer-retarget-independent-v1'
L=E/'persistent-string-promotion-boundary-preparation-root-launch-v11'
CAP=E/'persistent-string-promotion-boundary-preparation-source-v10'
HERE=Path(__file__).resolve().parent
checked={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def write(p,b):
    with p.open('xb')as f:f.write(b);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def save(p,x):return write(p,(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
for path,h in [(A/'manifest.json','5a5aff480bc3518800dfa51f11d161320aa19e591dc67ee42c3c0e9ae064c6ec'),
               (P/'source-manifest.json','550698773af77c3aa3be586c3a1b4d376aa7d3c7b7605ff65239fae5e74e8065')]:
    m=doc(path,h)
    for p,j in m['checked_files'].items():read(p,j)
doc(A/'freeze.json','82352ddb71e6d69c51b771cafae69db61334e02c7aa170ffe71c5be22d192d3d')
doc(P/'freeze.json','5115d546bf4df6b769cb3288356a94f51539ec4e12f77a49766884905914b363')
peer_ref={'path':str(P/'review-v2.json'),'sha256':'e5f7ba89a36e16bcde7d023e12cf542e6f992030086c1a802fe1d27568cb9434'}
actual_ref={'path':str(P/'actual-resolution-review-v2.json'),'sha256':'95eaf0e07cd3587b3242399c2e6754b144b87fe3fe66bb1bd25e09185a918e51'}
peer=doc(peer_ref['path'],peer_ref['sha256']);actual=doc(actual_ref['path'],actual_ref['sha256'])
for r in (peer,actual):
    assert r['source_review_passed']is True and r['blocking_findings']==[]
    assert all(r[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','issuer_imported_or_executed','actual_target_writes','runtime_admission'))
assert peer['check_count']==109 and peer['rejection_count']==72 and actual['check_count']==16
assert actual['actual_review_resolution_passed']is True and peer['exact_six_literal_baseline_reconstruction']is True
oldroot=doc(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v1.json','c4d8e53d08e8cee9020235ae26a93174d120255931d9e1000465e4d7fafd7b25')
old=read(oldroot['source']['path'],oldroot['source']['sha256'])
candidate=read(A/'issue-request.held.py','5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b')
assert len(candidate)==3546
text=old.decode()
for before,after in [
 ('persistent-string-promotion-boundary-preparation-source-v9','persistent-string-promotion-boundary-preparation-source-v10'),
 ('persistent-string-promotion-boundary-preparation-root-launch-v10','persistent-string-promotion-boundary-preparation-root-launch-v11'),
 ('persistent-string-promotion-boundary-preparation-root-source-review-v9.json','persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),
 ('persistent-string-promotion-boundary-preparation-root-disposition-v10.json','persistent-string-promotion-boundary-preparation-root-disposition-v11.json'),
 ('persistent-string-promotion-boundary-preparation-v10','persistent-string-promotion-boundary-preparation-v11')]:
    assert text.count(before)==1;text=text.replace(before,after)
assert text.encode()==candidate
capture_ref={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':'be96850c3850a5c91b6bf8fa8e3a14902fa175f8cd78e0134679fde1de6ef5df'}
capture=doc(capture_ref['path'],capture_ref['sha256'])
assert capture['source_review_passed']is True and len(capture['checked_files'])==10
confirmer_ref=capture['acceptance_helper'];confirmer=read(confirmer_ref['path'],confirmer_ref['sha256'])
assert confirmer_ref['sha256']=='fd03aa4f5d6e2a17936c0563bc5cdcfc4c678c25d0a8e8edc3a8aaebc4d098fa' and len(confirmer)==15368
for name in ('command-template.json','root-request-template.json'):
    read(CAP/name,capture['checked_files'][str(CAP/name)])
assert str(A/'resolved-source-generation.json')in checked
resolved=doc(A/'resolved-source-generation.json',checked[str(A/'resolved-source-generation.json')])
assert resolved['candidate_sha256']==hashlib.sha256(candidate).hexdigest() and resolved['candidate_bytes']==len(candidate)
assert resolved['capture_root_source_review']==capture_ref and resolved['mandatory_dispatch_review_sha256']==capture_ref['sha256']
assert resolved['capture_independent_source_review']==capture['independent_source_review']
assert resolved['actual_request_issued']is False and resolved['issuer_imported_or_executed']is False
directory=doc(oldroot['directory_contract']['path'],oldroot['directory_contract']['sha256'])
directory.update(directory=str(L),held_issuer_source={'path':str(L/'issue-request.py'),'sha256':hashlib.sha256(candidate).hexdigest()},
    copied_confirmer_source={'path':str(L/'confirm-preparation.py'),'sha256':hashlib.sha256(confirmer).hexdigest()})
directory['outside_directory_artifacts']=[s.replace('boundary-preparation-v10','boundary-preparation-v11').replace('boundary-selection-v10-draft','boundary-selection-v11-draft')for s in directory['outside_directory_artifacts']]
assert directory['direct_child_limit']==32 and directory['planned_fixed_count']==6
assert not os.path.lexists(L)
offline=save(HERE/'offline-review.json',{'schema':'promotion_v13_retry_capture_issuer_root_offline_source_review_v1',
    'checked_files':dict(sorted(checked.items())),'independent_source_review':peer_ref,'independent_actual_resolution_review':actual_ref,
    'exact_five_literal_changes_from_previous_actual_issuer':True,'all_other_issuer_bytes_unchanged':True,
    'resource_floor_bytes':11*2**30,'disk_floor_bytes':4*2**30,'issuer_or_confirmer_executed':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
directory_ref=save(HERE/'directory-contract.json',directory)
L.mkdir()
issuer_ref=write(L/'issue-request.py',candidate);placed_confirmer=write(L/'confirm-preparation.py',confirmer)
runtime={issuer_ref['path']:issuer_ref['sha256'],placed_confirmer['path']:placed_confirmer['sha256'],capture_ref['path']:capture_ref['sha256'],
    str(CAP/'command-template.json'):capture['checked_files'][str(CAP/'command-template.json')],str(CAP/'root-request-template.json'):capture['checked_files'][str(CAP/'root-request-template.json')]}
assert len(runtime)==5
record=copy.deepcopy(oldroot)
record.update(schema='promotion_v13_capture_issuer_root_source_review_v2',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    source=issuer_ref,confirmer_source=placed_confirmer,capture_root_source_review=capture_ref,checked_files=runtime,
    independent_source_review=peer_ref,independent_checks=109,independent_actual_resolution_review=actual_ref,
    independent_actual_resolution_checks=16,offline_root_review=offline,directory_contract=directory_ref,
    future_dispatch_required_root_source_review_sha256=capture_ref['sha256'])
assert all(record[k]is False for k in ('actual_capture_performed','actual_request_issued','execution_authorization','final_phase_budget_admitted','full_port_complete','proof_acceptance'))
root=save(C/'persistent-string-promotion-v13-capture-issuer-root-source-review-v2.json',record)
print(json.dumps({'root_issuer_source_review':root,'placed_issuer':issuer_ref,'placed_confirmer':placed_confirmer,
    'runtime_source_pin_count':len(runtime),'offline_metadata_pin_count':len(checked),'actual_request_issued':False,'full_port_complete':False},sort_keys=True))
