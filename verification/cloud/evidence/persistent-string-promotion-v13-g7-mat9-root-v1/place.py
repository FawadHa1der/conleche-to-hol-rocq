"""Place one reviewed MAT9 source file; do not execute the materializer."""
import datetime
import hashlib
import json
import os
import stat
import sys
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
REVIEW=C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json'
REVIEW_SHA='f35b6f357c354d1db358cfe2796e7711cdaba5e727e0a3697cc9cfeb1bdd90a5'
ISSUANCE_PEER=E/'persistent-string-promotion-v14-combined-source-issuance-independent-v1/review.json'
ISSUANCE_PEER_SHA='dd1faa1c1ee8f0546c3a37a8ea5412889515a8a1b8bf0b95d0f6bc9e77d1d858'

def sha(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def identity(s):return (s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
def read(path,h):
    p=Path(path);assert p.is_absolute() and p.is_relative_to(R) and str(p)==str(path) and '..' not in p.parts
    for q in [p,*p.parents]:assert not stat.S_ISLNK(q.lstat().st_mode)
    before=p.lstat();assert stat.S_ISREG(before.st_mode) and before.st_nlink==1 and before.st_size<=16*2**20
    fd=os.open(p,os.O_RDONLY|os.O_NOFOLLOW)
    try:
        assert identity(os.fstat(fd))==identity(before)
        with os.fdopen(fd,'rb',closefd=False) as f:raw=f.read(16*2**20+1)
        assert identity(os.fstat(fd))==identity(before)
    finally:os.close(fd)
    assert identity(p.lstat())==identity(before) and len(raw)==before.st_size and sha(raw)==h,str(p)
    return raw
def save(p,raw):
    assert p.is_relative_to(R) and not p.exists() and not p.is_symlink()
    p.parent.mkdir(parents=True,exist_ok=True)
    assert p.parent.resolve(strict=True)==p.parent
    with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==raw
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}

assert sys.flags.isolated and sys.dont_write_bytecode and sys.flags.optimize==0
review=json.loads(read(REVIEW,REVIEW_SHA))
assert review['issuer']=='root' and review['source_review_passed'] is True and review['blocking_findings']==[]
for key in ('actual_targets_written','canonical_MAT9_source_clearance_issued','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):assert review[key] is False
issuance_peer_raw=read(ISSUANCE_PEER,ISSUANCE_PEER_SHA)
issuance_peer=json.loads(issuance_peer_raw)
assert issuance_peer['source_issuance_review_passed'] is True and issuance_peer['blocking_findings']==[]
assert issuance_peer['check_count']==403 and issuance_peer['root_checked_count']==901 and issuance_peer['peer_checked_count']==900
for key in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete','operational_sources_imported_or_executed','physical_source_scan_repeated'):assert issuance_peer[key] is False
for role in ('root','peer'):
    assert {k:issuance_peer['canonical_'+role][k] for k in ('path','sha256')}==review['parameters']['source_'+role]
loaded={p:read(p,h) for p,h in review['checked_files'].items()}
assert all(len(loaded[p])==size for p,size in review['checked_metadata_sizes'].items())
builder=review['selected_builder'];namespace={'__name__':'reviewed_pure_mat9_builder','__file__':builder['path']}
exec(compile(loaded[builder['path']],builder['path'],'exec',dont_inherit=True,optimize=0),namespace)
metadata={p:loaded[p] for p in review['input_metadata']}
assert len(metadata)==10 and sum(map(len,metadata.values()))==review['input_metadata_bytes']==1330052
derived=namespace['build'](metadata,review['parameters'])
candidate=review['rederived_output_content'];target=Path(candidate['path'])
assert set(derived)=={'files','report'} and set(derived['files'])=={str(target)}
raw=derived['files'][str(target)]
assert len(raw)==candidate['bytes']==62250 and sha(raw)==candidate['sha256']
assert derived['report']==review['pure_derivation_report']
assert not target.exists() and not target.is_symlink() and not (O/'generation.json').exists()
started=datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds')
output=save(target,raw)
pure=save(O/'pure-derivation.json',encode(derived['report']))
record={'schema':'promotion_v13_g7_mat9_actual_source_generation_v1','issuer':'root',
        'started_utc':started,'finished_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'builder_root_source_review':{'path':str(REVIEW),'sha256':REVIEW_SHA},
        'combined_issuance_independent_review':{'path':str(ISSUANCE_PEER),'sha256':ISSUANCE_PEER_SHA},
        'selected_builder':builder,'parameters':review['parameters'],'input_metadata':review['input_metadata'],
        'source_review_metadata_files_rehashed':len(loaded),'actual_output':output,
        'pure_derivation':pure,'actual_source_files_written':1,'actual_source_bytes_written':62250,
        'all_old_sources_and_failures_preserved':True,'six_source_descriptors_only':True,
        'output_source_module_compiled_or_executed':False,'canonical_MAT9_source_clearance_issued':False,
        'full_capture_or_provider_or_proof_executed':False,'execution_authorization':False,
        'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
generation=save(O/'generation.json',encode(record))
print(json.dumps({'source_generation':generation,'actual_output':output,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
