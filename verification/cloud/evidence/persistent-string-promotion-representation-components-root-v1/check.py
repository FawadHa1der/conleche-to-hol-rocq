"""Root finite component verification. Does not run provider or operational entrypoints."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-recovery-gate-source-v13';D=Path(__file__).parent
checked={};raws={};manifest_members=set();historical_members=set()
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,expected=None):
 p=Path(p);assert p.is_relative_to(C) and not p.is_symlink(),str(p)
 b=p.read_bytes();assert len(b)<=32*2**20,str(p)
 h=sha(b);assert expected is None or h==expected,(str(p),h,expected)
 assert str(p)not in checked or checked[str(p)]==h,str(p)
 checked[str(p)]=h;raws[str(p)]=b;return b
def doc(p,expected=None):return json.loads(read(p,expected))
def map_read(value,historical=False):
 assert type(value)is dict
 for p,h in value.items():
  assert type(p)is str and type(h)is str
  assert Path(p).suffix in ('.py','.json','.md','.txt','.diff','.stdout','.stderr','.ml','.m4'),p
  read(p,h);manifest_members.add(p)
  if historical:historical_members.add(p)
def desc(v):return doc(v['path'],v['sha256'])
def put(p,value):
 b=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':sha(b)}
seeds=[
 (H/'historical-representation-source-v1/source-manifest.json','8910ddeafdb2c56520f5ef644289bbb44e10452d10bcfec9ef7bb83b61282f1b','files'),
 (H/'historical-representation-source-v1/source-freeze.json','7ef730a0e98389fb3579067f827945d8bb09dfa817b357f4a359853fd2cda494',None),
 (H/'historical-representation-independent-v1/provider-review-v1/manifest.json','1ca076ded6c80fdb24ebfea274390049ffeaf4b38d39096110dc364d3824baf3','files'),
 (H/'historical-representation-independent-v1/provider-review-v1/freeze.json','8c5ef6e8d6c9ed0dc92f975b41fd7898ad1b1b534b61498acb0e6ade4c6d4d4f',None),
 (H/'historical-representation-independent-v1/provider-review-v1/review.json','ad439bfe93f51e5946699438004bf472957274a19e4d927e98e8856b03f1fea1','checked_files'),
 (H/'helper-representation-integration-v1/source-manifest.json','3ba7abf1984c9073e8249ce966c78e4b1585ec6c1ed4e5e104562e141de75608','files'),
 (H/'helper-representation-integration-v1/source-freeze.json','2709bd59993a74eb70cba4c3517860074144b306ffb1cf419768c8711d7510bb',None),
 (H/'helper-representation-integration-independent-v1/manifest.json','73182fa0a11bbfac47fb7dacd4a7150ece626fcb962f9cf35a10e6dc6d0dbdf7','checked_files'),
 (H/'helper-representation-integration-independent-v1/freeze.json','03dce2773986c34b1ad347d79865725ca289aebba07dc8fa1f8f06bdbf12a24d',None),
 (H/'helper-representation-integration-independent-v1/review.json','af2fa20a1e523fe60c92f227e42318dbfa84a1dbc3f7f57d45b743e06a480de0','checked_files'),
 (E/'persistent-string-promotion-targeted-compact-metadata-source-v1/manifest.json','358f3d18caaa015bc93b68fa7a579a7574eac5f35ca73ffd28ba2476f46eeb7e','files'),
 (E/'persistent-string-promotion-targeted-compact-metadata-source-v1/freeze.json','d36dc90f9ec7152c8aeaba7c8783d46dc4a207a674027917df96298898a8edef',None),
 (E/'persistent-string-promotion-targeted-compact-metadata-independent-v1/manifest.json','f5d7127cf2379a327e67994494b131deca2615617961225eb02125e7a836f71b','checked_files'),
 (E/'persistent-string-promotion-targeted-compact-metadata-independent-v1/freeze.json','d2204975a6c490512699ecec94e27075bef38e1a95cea689d272a418a4c927c2',None),
 (E/'persistent-string-promotion-targeted-compact-metadata-independent-v1/review.json','c1d54761f1641497c0d44dd3730e147ea4c8a9c457ac136a9d16c8c7bf76e653','checked_files'),
 (C/'persistent-string-promotion-targeted-compact-metadata-root-source-review-v1.json','7ac7a529b4bf76a1dc02585c4c90773cd8650ac8cbc0d720f9a5f04b76b33428','checked_files'),
 (E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/manifest.json','1b7d6620464a547093494632fabd338a5209e606490892403df090fe256368ae','checked_source_and_retained_metadata'),
 (E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/freeze.json','87289439a2ec4b4198bb7f40420576cc13d1cc1955eddd9757560783af1c3771',None),
 (E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/review.json','8d3792a97f7e356de2df81dd1814e3bd893bab46911cad99ee7f34fc19cb236c',None),
]
records={}
for p,h,key in seeds:
 d=doc(p,h);records[str(p)]=d
 assert d['full_port_complete']is False and d['proof_acceptance']is False
 if key:map_read(d[key])
ledger=doc(H/'historical-representation-source-v1/historical-authoring-ledger.json')
assert ledger['runtime_closure_authority']is False
map_read(ledger['historical_files'],True)
provider=records[str(H/'historical-representation-independent-v1/provider-review-v1/review.json')]
helper=records[str(H/'helper-representation-integration-independent-v1/review.json')]
compact=records[str(E/'persistent-string-promotion-targeted-compact-metadata-independent-v1/review.json')]
budget=records[str(E/'persistent-string-promotion-v13-phase-buffer-budget-independent-v1/review.json')]
assert provider['source_review_passed']is True and provider['check_count']==123 and provider['metadata_check_count']==288
assert provider['provider_component_source_clearance']is True and provider['combined_integration_source_clearance']is False and provider['runtime_admission']is False
assert helper['source_review_passed']is True and helper['blocking_findings']==[] and helper['independent_concrete_checks']==32 and helper['independent_pure_fixture_checks']==49
assert helper['physical_Inputs_unchanged']is True and helper['same_Inputs_failed_factory_retry_refused']is True
assert compact['source_review_passed']is True and compact['blocking_findings']==[] and compact['check_count']==566 and compact['pure_fixture_count']==92
assert compact['compact_encoding_is_streaming']is False and compact['hard_heap_or_RSS_bound_claimed']is False
assert budget['source_analysis_complete']is True and budget['base_file_count']==15311 and budget['base_stat_bytes']==1857824235
for key in ('all_final_additions_counted','complete_final_phase_budget_proved','final_physical_feasibility_accepted','hard_python_heap_or_RSS_bound_proved'):
 assert budget[key]is False
for v in budget['artifacts'].values():read(v['path'],v['sha256'])
# Parse only the selected current implementations. Historical failed drafts are evidence.
selected=[
 (H/'historical-representation-source-v1/provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'),
 (H/'historical-representation-source-v1/stream-verifier/stream_verifier.py','4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'),
 (H/'helper-representation-integration-v1/recovery_operational_v13.represented.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'),
 (E/'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py','fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962')]
for p,h in selected:ast.parse(read(p,h),filename=str(p))
policy=doc(H/'historical-representation-source-v1/fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43')
read(Path(__file__))
inventory=put(D/'inventory.json',{'schema':'promotion_representation_components_root_inventory_v1','files':checked,'file_count':len(checked),'bytes':sum(map(len,raws.values())),'historical_authoring_files_preserved':len(historical_members),'runtime_closure_authority':False,'proof_acceptance':False,'full_port_complete':False})
report=put(C/'persistent-string-promotion-representation-components-root-checkpoint-v1.json',{
 'schema':'promotion_representation_components_root_checkpoint_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'inventory':inventory,
 'component_source_review_passed':True,'provider_independent_checks':123,'provider_metadata_checks':288,'helper_concrete_checks':32,'helper_fictional_checks':49,'compact_independent_checks':566,'compact_fictional_fixtures':92,
 'historical_authoring_ledger_preserved_as_evidence_only':True,'selected_current_sources_parsed':len(selected),
 'existing_caps_unchanged':{'paths':16384,'per_leaf_bytes':268435456,'physical_input_bytes':2147483648},
 'phase_budget_analysis_preserved':True,'all_final_additions_counted':False,'complete_final_phase_budget_proved':False,'hard_python_heap_or_RSS_bound_proved':False,
 'combined_operational_source_clearance':False,'final_physical_feasibility_accepted':False,'archive_or_native_payloads_read':False,'actual_prepare_or_capture_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
allow=sorted(set(checked)|{inventory['path'],report['path']})
with(D/'commit-allowlist.txt').open('x')as f:f.write(''.join(str(Path(p).relative_to(R))+'\n'for p in allow))
print(json.dumps({'inventory':inventory,'checkpoint':report,'checked_files':len(checked),'checked_bytes':sum(map(len,raws.values())),'historical_files':len(historical_members),'selected_sources_parsed':len(selected),'actual_runtime_performed':False,'full_port_complete':False},sort_keys=True))
