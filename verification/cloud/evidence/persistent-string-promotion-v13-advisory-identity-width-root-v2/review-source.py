"""Root source review for the retry advisory stat-only width observer."""
import datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P=E/'persistent-string-promotion-v13-advisory-identity-width-source-v2'
checked={}
def read(p,h):
    p=Path(p);assert p.is_relative_to(C) and p.is_file() and not p.is_symlink() and p.stat().st_size<=16*2**20
    b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
    assert str(p)not in checked or checked[str(p)]==h
    checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
m=doc(P/'manifest.json','c87f43275183e5c44b44f36e9970cc884764029b338ac83642fe7be4d87ba4cc')
for d in m['artifacts'].values():assert len(read(d['path'],d['sha256']))==d['bytes']
f=doc(P/'freeze.json','9b546e59446a423bbdff044ffa1834f60b18be6aad95aa6cdcf02c9cb362109e')
peer_ref={'path':str(P/'independent-v1/review-v1.json'),'sha256':'1e41761b476378deb91f13e63627a396c65fb194897edd5216841d1fe4f1eaa7'}
peer=doc(peer_ref['path'],peer_ref['sha256'])
assert peer['source_review_passed']is True and peer['blocking_findings']==[]
assert all(peer[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete','runtime_admission','observer_executed','new_identity_widths_observed','selected_payload_read_or_statted'))
for p,h in peer['checked_source_metadata'].items():read(p,h)
delta=doc(P/'source-retarget.json','1473b41435823696fc675bd08ef0115e42a08fecf2381c7b35f975c61affb6cf')
old=delta['historical_source'];new=delta['new_source']
old_raw=read(old['path'],old['sha256']);new_raw=read(new['path'],new['sha256'])
assert new['sha256']=='a34b7094b4f75c13370aedb8de3657ae963597351a4b504888b8e6c33bdf544d'
assert peer['all_other_source_bytes_conserved']is True and peer['all_other_module_AST_conserved']is True
assert delta['collection_and_serializer_algorithms_unchanged']is True
assert delta['actual_input_count_from_metadata']==15721 and delta['actual_advisory_size_sum_from_metadata']==1879160269
ns={'__name__':'review_only_advisory_width_source'}
exec(compile(new_raw,new['path'],'exec'),ns)
assert ns['SELF']==P/'observe.py'
assert ns['OUTPUT']==E/'persistent-string-promotion-v13-advisory-identity-width-observation-v2'
assert ns['MAX_FILES']==16384 and ns['MAX_TOTAL']==2147483648 and ns['MAX_LEAF']==268435456
assert ns['PROVIDER_PHYSICAL_MAX']==1947615720
for name in ('DECLARATION','CENSUS','ROOT_OBSERVATION'):
    d=ns[name];read(d['path'],d['sha256'])
record={'schema':'promotion_v13_retry_advisory_identity_width_root_source_review_v1','issuer':'root',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source':new,
    'independent_source_review':peer_ref,'checked_files':dict(sorted(checked.items())),
    'source_review_passed':True,'blocking_findings':[],
    'scope':'Only advisory lstat widths of the exact selected leaves and unique ancestors, plus fixed source/metadata bootstrap reads. No selected payload contents, identity acceptance, provider, capture or operational gate.',
    'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
dest=C/'persistent-string-promotion-v13-advisory-identity-width-root-source-review-v2.json'
b=(json.dumps(record,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
with dest.open('xb')as out:out.write(b)
print(json.dumps({'root_source_review':{'path':str(dest),'sha256':hashlib.sha256(b).hexdigest()},'checked_metadata_files':len(checked),'full_port_complete':False},sort_keys=True))
