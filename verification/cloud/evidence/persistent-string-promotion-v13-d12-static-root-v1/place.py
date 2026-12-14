"""Root placement of three reviewed static D12 files, without running them."""
import datetime
import hashlib
import json
import os
import stat
import sys
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v13-d12-static-root-v1'
REVIEW=C/'persistent-string-promotion-v13-d12-static-builder-root-source-review-v1.json'
REVIEW_SHA='924e8070c69d6da18ad35af6d3513737a048aa1ec3e9ddf5de3fc1a9dcf21202'
MAT_PEER=E/'persistent-string-promotion-v13-g7-mat9-canonical-issuance-independent-v1/review.json'
MAT_PEER_SHA='e3ecadbb578a9f6d14420e4d0e0a27aa98825a14cf84801533f379ae8f881047'

def sha(b):return hashlib.sha256(b).hexdigest()
def encoded(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def identity(s):return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def read(path,h):
    p=Path(path);assert p.is_absolute() and p.is_relative_to(R) and str(p)==str(path) and '..' not in p.parts
    for q in [p,*p.parents]:assert not stat.S_ISLNK(q.lstat().st_mode)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=32*2**20
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        assert identity(os.fstat(fd))==identity(before)
        with os.fdopen(fd,'rb',closefd=False) as f:b=f.read(32*2**20+1)
        assert identity(os.fstat(fd))==identity(before)
    finally:os.close(fd)
    assert identity(p.lstat())==identity(before) and len(b)==before.st_size and sha(b)==h,str(p)
    return b
def save(p,raw):
    assert p.is_relative_to(R) and not p.exists() and not p.is_symlink()
    p.parent.mkdir(parents=True,exist_ok=True);assert p.parent.resolve(strict=True)==p.parent
    with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==raw
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}

assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
review=json.loads(read(REVIEW,REVIEW_SHA));mat=json.loads(read(MAT_PEER,MAT_PEER_SHA))
assert review['issuer']=='root' and review['source_review_passed'] is True and review['blocking_findings']==[]
assert mat['issuance_review_passed'] is True and mat['blocking_findings']==[] and mat['check_count']==84 and mat['negative_case_count']==43
for record in (review,mat):
    for key in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):assert record[key] is False
assert review['actual_target_placement'] is review['canonical_planner_source_clearance_issued'] is review['driver_bytes_generated'] is False
loaded={p:read(p,h) for p,h in review['checked_files'].items()}
assert all(len(loaded[p])==n for p,n in review['checked_metadata_sizes'].items())
params=json.loads(loaded[review['parameters']['path']])
for role in ('peer','root'):
    assert {k:mat['canonical_'+role][k] for k in ('path','sha256')}==params['materializer_'+role]
builder=review['selected_builder'];ns={'__name__':'reviewed_pure_D12_source_builder','__file__':builder['path']}
exec(compile(loaded[builder['path']],builder['path'],'exec',dont_inherit=True,optimize=0),ns)
metadata={p:loaded[p] for p in review['input_metadata']}
assert len(metadata)==37 and sum(map(len,metadata.values()))==13527326
derived=ns['static_packet'](params,metadata)
assert set(derived['held_files'])==set(review['rederived_outputs']) and derived['audit']==review['pure_API_audit']
for p,b in derived['held_files'].items():
    assert review['rederived_outputs'][p]=={'sha256':sha(b),'bytes':len(b)}
    assert not Path(p).exists() and not Path(p).is_symlink()
assert len(derived['held_files'])==3 and sum(map(len,derived['held_files'].values()))==33494
assert not (O/'generation.json').exists()
started=datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds')
outputs={p:save(Path(p),b) for p,b in derived['held_files'].items()}
audit=save(O/'pure-derivation.json',encoded(derived['audit']))
record={'schema':'promotion_v13_D12_actual_static_source_generation_v1','issuer':'root',
        'started_utc':started,'finished_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'builder_root_source_review':{'path':str(REVIEW),'sha256':REVIEW_SHA},
        'MAT9_issuance_independent_review':{'path':str(MAT_PEER),'sha256':MAT_PEER_SHA},
        'selected_builder':builder,'parameters':review['parameters'],'input_metadata':review['input_metadata'],
        'source_review_metadata_files_rehashed':len(loaded),'actual_outputs':outputs,
        'actual_source_files_written':3,'actual_source_bytes_written':33494,
        'pure_derivation':audit,'static_carrier_count_not_final_SC':15731,
        'all_old15721_pairs_retained_in_static_carrier':True,'old_sources_and_failures_preserved':True,
        'driver_bytes_generated':False,'canonical_planner_source_clearance_issued':False,
        'generated_planner_driver_or_MAT_executed':False,'payload_read_or_stat_performed':False,
        'actual_final_SC_count':None,'actual_final_SC_bytes':None,
        'full_capture_or_provider_or_proof_executed':False,'execution_authorization':False,
        'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
generation=save(O/'generation.json',encoded(record))
print(json.dumps({'source_generation':generation,'actual_source_files_written':3,'actual_source_bytes_written':33494,
                  'driver_generated':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
