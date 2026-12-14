"""Root bounded MAT9 source and direct-map review, without canonical issuance."""
import ast
import datetime
import hashlib
import json
import os
import stat
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-boundary-builder-root-source-v9'
S=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1'
checked={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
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
    item={'bytes':len(raw),'sha256':h};assert str(p) not in checked or checked[str(p)]==item
    checked[str(p)]=item;assert sum(v['bytes'] for v in checked.values())<=64*2**20
    return raw
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]['sha256']}
def sources(raw):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='SOURCES']
    assert len(nodes)==1
    return ast.literal_eval(nodes[0].value)

target=E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'
raw=read(target,'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c')
baseline=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
old=read(baseline,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
proposal=doc(S/'review-map-proposal.json','490d8c6501782d0cd944ace8c12060643097f2b6081e8fb5933baffb459cc853')
map_review=doc(S/'independent-v1/review-map-scope.json','4b76425373f8051a0dfa8b78066dbb0abfbe0fffe016a1e02f35a32ece8a980e')
concrete=doc(S/'independent-v1/review.json','2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67')
assert proposal['proposal_checks_passed'] is True and proposal['blocking_findings']==[]
assert map_review['proposal_review_passed'] is True and map_review['blocking_findings']==[] and map_review['check_count']==21
assert concrete['source_derivation_and_placement_review_passed'] is True and concrete['blocking_findings']==[] and concrete['check_count']==54
for d in (proposal,map_review,concrete):
    for key in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete'):assert d[key] is False
assert concrete['checked_files']=={str(target):sha(raw)}
assert concrete['whole_actual_held_and_pure_source_equal'] is concrete['whole_pure_report_equal'] is True
old_refs,new_refs=sources(old),sources(raw)
assert len(old_refs)==len(new_refs)==27 and set(old_refs)==set(new_refs)
changed=[name for name in old_refs if old_refs[name]!=new_refs[name]]
assert set(changed)=={'helper','plan','outer','guard','source_root','source_peer'}
expected=old
for name in changed:
    for before,after in zip(old_refs[name],new_refs[name]):
        a,b=before.encode('ascii'),after.encode('ascii');assert expected.count(a)==1
        expected=expected.replace(a,b,1)
assert expected==raw and len(raw)==len(old)==62250
direct={str(target):sha(raw)}
for p,h in new_refs.values():
    assert p not in direct or direct[p]==h
    direct[p]=h
assert len(direct)==28 and direct==proposal['proposed_peer_checked_files']==proposal['proposed_root_checked_files_without_pending_peer']==map_review['proposed_direct_peer_map']
for p,h in direct.items():read(p,h)
old_root=doc(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188')
old_peer=doc(C/'persistent-string-promotion-boundary-builder-independent-source-review-v8.json','675f88b5d2ac037796f7a66c71f60ed87938af566382ae47ef859f1f310686aa')
old_SC=doc(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447')['input_refs']
assert len(old_SC)==15721 and len(old_root['checked_files'])==30 and len(old_peer['checked_files'])==28
assert all(old_SC.get(p)==h for record in (old_root,old_peer) for p,h in record['checked_files'].items())
retained={p:h for p,h in direct.items() if old_SC.get(p)==h}
new={p:h for p,h in direct.items() if p not in old_SC}
assert len(retained)==21 and len(new)==7 and len(retained)+len(new)==28
assert sum(checked[p]['bytes'] for p in new)==1084993
record={'schema':'promotion_v13_mat9_root_direct_source_observation_v1','issuer':'root',
        'recorded_utc':datetime.datetime.now(datetime.UTC).isoformat(timespec='microseconds'),
        'source_review_passed':True,'blocking_findings':[],'source':ref(target),'baseline':ref(baseline),
        'direct_source_map':direct,'direct_source_count':28,
        'source_conservation_exact_six_roles':sorted(changed),'all_other_source_bytes_preserved':True,
        'concrete_source_review':ref(S/'independent-v1/review.json'),
        'direct_map_proposal':ref(S/'review-map-proposal.json'),
        'independent_map_review':ref(S/'independent-v1/review-map-scope.json'),
        'checked_source_metadata':checked,'metadata_file_count':len(checked),
        'metadata_bytes':sum(v['bytes'] for v in checked.values()),
        'old_complete_review_maps_retained_in_old_SC':True,
        'direct_new_pairs_count':7,'direct_new_pair_bytes':1084993,
        'old15721_selection_still_required':True,'new_map_is_not_inherited_old_map_shape':True,
        'nested_combined901_and_historical_source_obligations_unchanged':True,
        'new_current_SC_or_payload_identity_or_absence_observed':False,
        'canonical_peer_or_root_issued':False,'materializer_or_provider_executed':False,
        'final_U_K_R_fit_established':False,'execution_authorization':False,
        'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(record,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();p=O/'source-observation.json'
with p.open('xb') as f:f.write(b);f.flush();os.fsync(f.fileno())
print(json.dumps({'source_observation':{'path':str(p),'sha256':sha(b),'bytes':len(b)},'metadata_files':len(checked),'metadata_bytes':record['metadata_bytes'],'direct_map_count':28,'canonical_reviews_issued':False,'full_port_complete':False},sort_keys=True))
