"""Finite source checkpoint; no operational payload or recursive closure reads."""
import datetime
import hashlib
import json
import os
import stat
import subprocess
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v14-mat9-root-checkpoint-v1'
observed={};groups={}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,expected=None):
    p=Path(p);assert p.is_relative_to(R) and p.resolve(strict=True)==p
    s=p.lstat();assert stat.S_ISREG(s.st_mode) and s.st_nlink==1 and s.st_size<=16*2**20
    def identity(t):return (t.st_dev,t.st_ino,t.st_mode,t.st_nlink,t.st_size,t.st_mtime_ns,t.st_ctime_ns)
    raw=p.read_bytes();assert identity(p.lstat())==identity(s) and len(raw)==s.st_size
    h=sha(raw);assert expected is None or h==expected,str(p)
    return raw
def addgroup(name,paths,count):
    assert name not in groups and len(paths)==len(set(paths))==count
    normalized=[]
    for p in paths:
        p=Path(p);p=p if p.is_absolute() else R/p
        rel=str(p.relative_to(R));assert rel not in observed
        raw=read(p);observed[rel]={'sha256':sha(raw),'bytes':len(raw)};normalized.append(rel)
    groups[name]=sorted(normalized)
def fromlist(name,directory,digest,count):
    paths=read(directory/'commit-allowlist.txt',digest).decode().splitlines()
    addgroup(name,paths,count)
def save(p,value):
    raw=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
    with p.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    return {'path':str(p),'sha256':sha(raw),'bytes':len(raw)}

assert subprocess.check_output(['git','diff','--cached','--name-only'],cwd=R)==b''
head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()
assert head.startswith('c971ec66')
fromlist('held_combined_peer',E/'persistent-string-promotion-v14-combined-peer-held-v1','dc3da6990e29d9f004e134a86aa2c1207c2a7149ea2c805b57f0ee94bbe6dfda',30)
fromlist('actual_combined_issuance_peer',E/'persistent-string-promotion-v14-combined-source-issuance-independent-v1','6c35dc5ae9c247e151da75534bd569fedfb35a43a5def691f0421017a9bb0422',31)
fromlist('compact_root_phase_addendum',E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v2/compact-root-addendum-v1','b5b0e5e79e2da789571d4a0cbd25e09e8d6cfb423ac2f4eb57375bc9feed9290',17)
M=E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
freeze=json.loads(read(M/'freeze.json','fbaf546df7a31e75b015034ea77b43c73b8f310d943eafd81a1a06232ee51e0f'))
read(M/'source-manifest.json','36697b6d635adc63de58dffe1b8de85fe635a9430def0a4b8380b8ef4f607f52')
addgroup('staged_MAT9_builder',freeze['own_packet_allowlist'],13)
peer=json.loads(read(M/'independent-v1/source-manifest.json','ea5d21db4e0cfd2682b92a83b4504dfbff01542d18bd2b269335df790455904f'))
read(M/'independent-v1/freeze.json','0702988ab62ac0b8a99cf2444b600a43100788cd72ddbbcb0146b1697f9a7089')
addgroup('staged_MAT9_builder_peer',[M/'independent-v1'/p for p in peer['own_finite_files']+['source-manifest.json','freeze.json','seal-tool-return.json']],17)
addgroup('combined_root_issuance',[E/'persistent-string-promotion-v14-combined-source-root-v1'/p for p in ['issue.py','generation.json','issuance-tool-return.json','resource-advisory.json']],4)
addgroup('canonical_combined_reviews',[C/'persistent-string-promotion-recovery-independent-source-review-v14.json',C/'persistent-string-promotion-recovery-root-source-review-v14.json'],2)
addgroup('root_MAT9_API_and_placement',[E/'persistent-string-promotion-v13-g7-mat9-root-v1'/p for p in ['review.py','source-review-tool-return.json','place.py','pure-derivation.json','generation.json','placement-tool-return.json']],6)
addgroup('MAT9_API_root_record',[C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json'],1)
addgroup('actual_MAT9_source',[E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'],1)
addgroup('root_status_documents',[R/'verification/STATUS.md',R/'verification/CLOUD_HANDOFF.json',C/'CONTINUE.md',C/'PROGRESS.md'],4)
assert len(observed)==126
assert all('mat9-resolved-source' not in p and 'd12-selection' not in p for p in observed)
assert json.loads(read(R/'verification/RESULTS.json'))['full_port_complete'] is False
assert json.loads(read(R/'verification/CLOUD_HANDOFF.json'))['full_port_complete'] is False
for p,v in observed.items():assert sha(read(R/p))==v['sha256']
record={'schema':'promotion_v14_combined_issuance_and_MAT9_root_checkpoint_inventory_v1',
        'recorded_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'parent_commit':head,'checked_files':dict(sorted(observed.items())),
        'selected_commit_files':sorted(observed),'selected_commit_count':len(observed),
        'total_bytes':sum(v['bytes'] for v in observed.values()),'groups':groups,
        'scope':'Finite completed source and metadata packets only; active MAT9 resolved/concrete and D12 source work excluded.',
        'canonical_combined_reviews_issued':True,'canonical_combined_issuance_independent_checks':403,
        'MAT9_source_placed':True,'MAT9_source_bytes':62250,
        'MAT9_canonical_source_clearance_issued':False,'new_complete_selection_generated':False,
        'new_capture_or_proof_run':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
inventory=save(O/'checkpoint-inventory.json',record)
controls=[str((O/p).relative_to(R)) for p in ['seal.py','checkpoint-inventory.json','checkpoint-tool-return.json','commit-allowlist.txt','staging-whitespace-review.json']]
allowlist=sorted(set(observed)|set(controls));assert len(allowlist)==131
with (O/'commit-allowlist.txt').open('x') as f:f.write('\n'.join(allowlist)+'\n')
print(json.dumps({'checkpoint_inventory':inventory,'selected_files':126,'selected_bytes':record['total_bytes'],'allowlist_count':131,'full_port_complete':False},sort_keys=True))
