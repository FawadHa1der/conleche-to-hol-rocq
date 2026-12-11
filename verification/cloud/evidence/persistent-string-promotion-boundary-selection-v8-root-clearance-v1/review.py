"""Root V8 finite metadata review with an exact held-source relocation only."""
import datetime,hashlib,json,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
H=E/(P+'boundary-selection-v8-draft');OLD=E/(P+'boundary-selection-v7-draft');checked={}
RESTORED=E/(P+'boundary-selection-root-review-v6/review.py');RESTORED_SHA='f339b4b5da80409383360928742a783b7c1c5010b04aa20a9f7f93c6cbfc2f9d'
HELD=E/(P+'capture-v7-census-refusal-v1/root-selection-review-colliding-source.py');HELD_SHA='580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(C)or(p.is_relative_to('/workspace/.proof-native')and p.suffix=='.json')
 assert p.suffix in ('.json','.py','.md','.txt','.diff')
 s=p.lstat();assert p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or d==h,p
 a=p.lstat();assert all(getattr(s,k)==getattr(a,k)for k in ('st_dev','st_ino','st_uid','st_gid','st_size','st_mtime_ns','st_ctime_ns','st_nlink','st_mode'))
 assert str(p)not in checked or checked[str(p)]==d
 checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
assert len(sys.argv)==2 and len(sys.argv[1])==64
pp=C/(P+'boundary-selection-independent-review-v8.json');peer=doc(pp,sys.argv[1])
assert peer['schema']=='persistent_string_promotion_boundary_selection_independent_review_v8'and peer['metadata_review_passed']is True and peer['blocking_findings']==[]
assert peer['reviewer']!='root'and peer['proof_acceptance']is False and peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
manifest=doc(H/'manifest.json','4429b61eedde5e9e04a99312aba903b70c756c4c85ad50d683db8fa1675113eb')
for p,h in manifest['checked_files'].items():raw(p,h)
doc(H/'selection-freeze.json','b29c2999a533051e649ebb0cafd91ed26de8963686b1f177f85fec11a78e096b')
raw(H/'assemble.final.py','1ef8cd6b9fa0252e16a1cebe2dcbe1076fbe7efa98cb710eb757b0178573de92')
binding=doc(H/'boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
base=doc(OLD/'boundary-bindings.draft.json','e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683')
assert len(binding)==len(base)==17 and len(binding['input_refs'])==7719 and len(base['input_refs'])==7570
assert all(binding[k]==base[k]for k in base if k not in ('recorded_utc','input_refs'))
assert all(binding['input_refs'].get(p)==h for p,h in base['input_refs'].items())
assert str(Path(__file__).resolve())not in binding['input_refs']
assert binding['input_refs'][str(RESTORED)]==RESTORED_SHA and binding['input_refs'][str(HELD)]==HELD_SHA
assert len(raw(RESTORED,RESTORED_SHA))==6075 and len(raw(HELD,HELD_SHA))==8828
closure=doc(H/'incremental-closure.json','5b096461fe63cdc2114adb7b35b8d1f48775a1a350d6c62a27ab0c729d427a11')
config=doc(H/'configuration.final.json')
computed=dict(base['input_refs']);relocations=[]
def add(p,h):
 q=str(HELD)if(p,h)==(str(RESTORED),HELD_SHA)else p
 if q!=p:relocations.append((p,q,h))
 assert q not in computed or computed[q]==h,(q,h)
 computed[q]=h
for r in closure['checked_map_roots'].values():
 value=doc(r['path'],r['sha256']);add(r['path'],r['sha256'])
 for p,h in value['checked_files'].items():add(p,h)
failure_ref=closure['checked_map_roots']['failure'];failure=doc(failure_ref['path'],failure_ref['sha256'])
assert failure_ref['sha256']=='153e53053a671d7a7951114246d860364f7560177a40a391d0b34a2219335b10'
assert failure['superseded_review_not_authority_for_new_admission']is True and failure['payload_read_count']==0
ap=closure['failure_accountability'];account=doc(ap['path'],ap['sha256'])
assert ap['sha256']=='143aef81c461e097b6f97dd04d0a518b44fd8e624d439b63a09f1c74f59acca0'
assert account['failure_accountability_review_passed']is True and account['blocking_findings']==[]and account['root_disposition']==failure_ref
add(ap['path'],ap['sha256'])
for p,h in account['checked_files'].items():add(p,h)
for path in (OLD/'boundary-bindings.draft.json',OLD/'history-selection.json'):
 if str(path)not in checked:doc(path)
 add(str(path),checked[str(path)])
assert closure['direct_metadata']==config['direct_metadata']and len(config['direct_metadata'])==19
assert closure['accountability_packet']==config['accountability_packet']and len(config['accountability_packet'])==9
for r in config['direct_metadata']+config['accountability_packet']:
 raw(r['path'],r['sha256']);add(r['path'],r['sha256'])
assert computed==binding['input_refs']
assert set(relocations)=={(str(RESTORED),str(HELD),HELD_SHA)}
addition={p:h for p,h in computed.items()if p not in base['input_refs']}
assert len(addition)==149 and addition==closure['added_input_refs']
ledger=doc(H/'metadata-read-ledger.json');assert len(ledger['checked_metadata_files'])==827
for p,row in ledger['checked_metadata_files'].items():assert len(raw(p,row['sha256']))==row['bytes']
for p,h in addition.items():assert checked.get(p)==h
census=doc(H/'leaf-size-metadata-final.json');rows=census['rows'];assert set(rows)==set(computed)
assert all(stat.S_ISREG(row['mode'])and row['nlink']==1 and 0<=row['size']<=256*2**20 for row in rows.values())
assert sum(row['size']for row in rows.values())==census['total_input_bytes_stat_only']==1666193488
assert sum(rows[p]['size']for p in base['input_refs'])==1638318523
assert len(rows)<=8192 and census['total_input_bytes_stat_only']<=2*2**30
hist=doc(H/'history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3');oldhist=doc(OLD/'history-selection.json')
assert hist['binding']==ref(H/'boundary-bindings.draft.json')
assert all(hist[k]==oldhist[k]for k in oldhist if k not in ('binding','checked_metadata_files'))
assert hist['checked_metadata_files']==dict(oldhist['checked_metadata_files'],**{str(H/'boundary-bindings.draft.json'):checked[str(H/'boundary-bindings.draft.json')]})
assert len(binding['post_disposition_jobs'])==7 and len(hist['leaders'])==467 and len(binding['all_known_control_pids'])==42
assert [j['session_id']for j in binding['post_disposition_jobs']]==[72360,87689,35992,None,46479,73700,64642]
for value in (base,failure,account):assert datetime.datetime.fromisoformat(value['recorded_utc'])<=datetime.datetime.fromisoformat(binding['recorded_utc'])
assert closure['root_review_e0de_is_superseded_for_new_admission']is True and closure['physical_validator_modified']is False
raw(Path(__file__).resolve())
out=C/(P+'boundary-selection-root-draft-review-v7.json');assert str(out)not in binding['input_refs']and not out.exists()
result={'schema':'persistent_string_promotion_boundary_selection_root_draft_review_v7','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'corrected_additive_metadata_selection_reviewed_pending_quiescent_physical_capture','binding':ref(H/'boundary-bindings.draft.json'),'independent_review':ref(pp),'checked_files':dict(sorted(checked.items())),'input_count':7719,'total_input_bytes_stat_only':1666193488,'post_disposition_command_jobs':7,'declared_worker_groups':467,'declared_control_pids':42,'all_7570_prior_physical_pins_unchanged':True,'only_binding_timestamp_and_input_map_changed':True,'added_inputs':149,'historical_held_source_projection':{'from':str(RESTORED),'sha256':HELD_SHA,'to':str(HELD)},'canonical_historical_source_restored':ref(RESTORED),'supersedes_selection_root_review':closure['checked_map_roots']['held_selection'],'failure_accountability':ap,'actual_complete_closure_verified':False,'actual_full_preparation_accepted':False,'all_original_payloads_reread':False,'all_writers_must_be_quiescent_during_physical_capture':True,'current_process_absence_observed':False,'physical_validator_modified':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b);print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'full_port_complete':False}))
