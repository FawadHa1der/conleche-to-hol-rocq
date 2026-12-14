"""Issue source-only MAT9 peer/root records from reviewed actual source bytes."""
import datetime
import hashlib
import json
import os
import stat
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-boundary-builder-root-source-v9'
H=E/'persistent-string-promotion-v13-g7-mat9-peer-held-v1'
PEER=C/'persistent-string-promotion-boundary-builder-independent-source-review-v9.json'
ROOT=C/'persistent-string-promotion-boundary-builder-root-source-review-v9.json'
checked={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(v):return (json.dumps(v,sort_keys=True,ensure_ascii=True,separators=(',',':'),allow_nan=False)+'\n').encode()
def identity(s):return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def read(path,h):
    p=Path(path);assert p.is_absolute() and p.is_relative_to(R) and str(p)==str(path) and '..' not in p.parts
    assert p.suffix in {'.json','.py','.md','.txt'}
    for q in [p,*p.parents]:assert not stat.S_ISLNK(q.lstat().st_mode)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=16*2**20
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        assert identity(os.fstat(fd))==identity(before)
        with os.fdopen(fd,'rb',closefd=False) as f:raw=f.read(16*2**20+1)
        assert identity(os.fstat(fd))==identity(before)
    finally:os.close(fd)
    assert identity(p.lstat())==identity(before) and len(raw)==before.st_size and sha(raw)==h,str(p)
    raw.decode('utf-8');assert b'\0' not in raw
    item={'sha256':h,'bytes':len(raw)};assert str(p) not in checked or checked[str(p)]==item
    checked[str(p)]=item;assert sum(v['bytes'] for v in checked.values())<=64*2**20
    return raw
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]['sha256']}
def save(p,raw):
    with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==raw
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}

assert not any(p.exists() or p.is_symlink() for p in (PEER,ROOT,O/'generation.json'))
observation=doc(O/'source-observation.json','d6e1efebab1a0ad660541ddb9fa259cc5c5f91615fdc3df8a6f0e0a8a9ae5bdc')
assert observation['issuer']=='root' and observation['source_review_passed'] is True and observation['blocking_findings']==[]
assert observation['direct_source_count']==28 and observation['all_other_source_bytes_preserved'] is True
assert observation['old_complete_review_maps_retained_in_old_SC'] is True
for p,v in observation['checked_source_metadata'].items():assert len(read(p,v['sha256']))==v['bytes']
parent_manifest=doc(H/'source-manifest.json','abaf81ca395609f60d1b0b7dcbdd4bc28f262b2c8b59430f0338e12ae47e9581')
parent_freeze=doc(H/'freeze.json','bec60d187763ef01c433e799bd7faa575814cd1f5cbfa16510014ac063eb83d1')
assert parent_freeze['source_manifest']=={**ref(H/'source-manifest.json'),'bytes':6104}
read(H/'independent-v1/source-manifest.json','6b675ecac43d999deaa01f665500cfbbe6dba86dfb36973e8c789c10c24a6b43')
read(H/'independent-v1/freeze.json','53d0f41426215ef9e677bc42a386c95da4bc96bf7241cd1790e5360d741d3379')
reviewpath=H/'independent-v1/review.json'
review=doc(reviewpath,'6dc290f38a14212251e40155dae2802df013ef80328ab473e4e68cf72b0250a6')
assert review['review_passed'] is True and review['blocking_findings']==[]
assert review['check_count']==69 and review['negative_case_count']==17
assert review['candidate_runtime_map_count']==28 and review['root_count_conditional_on_distinct_observed_actual_peer']==29
for p,h in review['offline_audit_checked_files'].items():read(p,h)
held=read(H/'independent-review.held.json','87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149')
peer=json.loads(held);assert len(held)==8728 and encode(peer)==held
assert review['candidate']==ref(H/'independent-review.held.json') and review['candidate_bytes']==len(held)
assert peer['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v8'
assert peer['reviewer']=='/root/control_actual_recovery/actual_verifier_peer' and peer['assembly_author']=='/root/control_actual_recovery'
assert peer['source_review_passed'] is True and peer['blocking_findings']==[]
assert peer['checked_files']==observation['direct_source_map'] and peer['source']==observation['source']
assert peer['scope']['nested_combined901_and_historical_contracts_unchanged'] is True
assert peer['scope']['old15721_selection_and_complete_old_review_maps_must_remain'] is True
for record in (observation,review,peer):
    for key in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):assert record[key] is False
assert len(peer['offline_source_review_provenance'])==7
for value in peer['offline_source_review_provenance'].values():read(value['path'],value['sha256'])
assert str(PEER) not in peer['checked_files'] and str(ROOT) not in peer['checked_files']
now=datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds')
assert datetime.datetime.fromisoformat(peer['recorded_utc'])<=datetime.datetime.fromisoformat(now)
assert datetime.datetime.fromisoformat(observation['recorded_utc'])<=datetime.datetime.fromisoformat(now)
peer_ref={'path':str(PEER),'sha256':sha(held)}
root={'schema':'persistent_string_promotion_boundary_builder_root_source_review_v8','issuer':'root','recorded_utc':now,
      'source_review_passed':True,'blocking_findings':[],'source':peer['source'],
      'checked_files':{**peer['checked_files'],str(PEER):sha(held)},'independent_source_review':peer_ref,
      'only_changed_source_refs':['helper','plan','outer','guard','source_root','source_peer'],
      'all_bytes_outside_six_source_descriptors_unchanged':True,
      'output_generation':'persistent-string-promotion-boundary-bindings-v10',
      'offline_source_review_provenance':{'root_direct_source_observation':ref(O/'source-observation.json'),
                                         'held_peer_record_review':ref(reviewpath),
                                         'held_peer_source_freeze':ref(H/'freeze.json')},
      'old15721_and_complete_historical_maps_still_required':True,
      'actual_full_preparation_accepted':False,'gate_issued':False,
      'compiler_launch_authorized':False,'execution_authorization':False,
      'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
assert len(root['checked_files'])==29
peer_output=save(PEER,held);root_output=save(ROOT,encode(root))
generation={'schema':'promotion_v13_mat9_canonical_source_review_issuance_v1','issuer':'root','recorded_utc':now,
            'source_review_passed':True,'blocking_findings':[],
            'canonical_peer':peer_output,'canonical_root':root_output,
            'source':peer['source'],'held_peer':ref(H/'independent-review.held.json'),
            'held_peer_record_review':ref(reviewpath),'root_direct_source_observation':ref(O/'source-observation.json'),
            'checked_source_metadata':checked,'metadata_file_count':len(checked),
            'metadata_bytes':sum(v['bytes'] for v in checked.values()),
            'peer_checked_file_count':28,'root_checked_file_count':29,
            'canonical_source_reviews_issued':True,'selected_payload_capture_or_stat_performed':False,
            'materializer_or_provider_executed':False,'new_complete_selection_generated':False,
            'final_U_K_R_fit_established':False,'execution_authorization':False,
            'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
result=save(O/'generation.json',encode(generation))
print(json.dumps({'generation':result,'canonical_peer':peer_output,'canonical_root':root_output,
                  'metadata_files':len(checked),'metadata_bytes':generation['metadata_bytes'],
                  'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
