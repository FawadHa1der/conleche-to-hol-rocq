"""Root finite selection review. No selected native payload or process scan."""
import datetime, hashlib, json, math, re, stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
P='persistent-string-promotion-';H=E/(P+'boundary-selection-v9-draft');B=E/(P+'boundary-selection-v8-draft')
checked={}
def strict(b):
 def pairs(xs):
  d={}
  for k,v in xs:
   assert k not in d,'duplicate key';d[k]=v
  return d
 def reject(x):raise ValueError(x)
 def finite(x):
  n=float(x);assert math.isfinite(n);return n
 return json.loads(b,object_pairs_hook=pairs,parse_constant=reject,parse_float=finite)
def ident(s):return {k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(R)or(p.is_relative_to('/workspace/.proof-native')and p.suffix=='.json')
 assert p.suffix in ('.json','.py','.md','.txt','.diff','.v','.sh')
 before=p.lstat();assert p.resolve()==p and stat.S_ISREG(before.st_mode)and before.st_nlink==1 and before.st_size<=16*2**20
 b=p.read_bytes();digest=hashlib.sha256(b).hexdigest();assert h is None or digest==h,str(p)
 assert ident(before)==ident(p.lstat());assert str(p)not in checked or checked[str(p)]==digest
 checked[str(p)]=digest;return b
def doc(p,h=None):return strict(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def readref(r):
 assert set(r)=={'path','sha256'};return doc(r['path'],r['sha256'])
def utc(x):
 t=datetime.datetime.fromisoformat(x);assert t.tzinfo and t.utcoffset()==datetime.timedelta(0);return t
def descriptors(x):
 if isinstance(x,dict):
  if set(x)=={'path','sha256'}:yield x
  else:
   for v in x.values():yield from descriptors(v)
 elif isinstance(x,list):
  for v in x:yield from descriptors(v)
peerpath=C/(P+'boundary-selection-independent-review-v9.json')
peer=doc(peerpath,'239edb4be3f6c0999fa56168790bde14d441f161696e7a2703e30878804c6ed5')
assert peer['schema']=='persistent_string_promotion_boundary_selection_independent_review_v9'
assert peer['metadata_review_passed']is True and peer['blocking_findings']==[]and peer['reviewer']=='history_union_peer'
assert peer['proof_acceptance']is peer['full_port_complete']is False
for p,h in peer['checked_files'].items():raw(p,h)
assert len(peer['checked_files'])==1074
for p,h in ((H/'manifest.json','3eaf445e2da33c783048eceb55df9d84e4b47b87ab6dd3843039b675a1ca126e'),(H/'independent-review/manifest.json','0ff5230c0a1e3a25eb4669228d2d6a903402f46bca68baa4071916c1a19cd60e')):
 m=doc(p,h);assert len(m['files'])==m['file_count']
 for name,digest in m['files'].items():raw(name,digest)
for p,h in ((H/'freeze.json','e850a55762a67b8b4c3380814c385fba45236f1f45fc71470dab2c9cb3df32b0'),(H/'independent-review/freeze.json','8ff526538b926763a57a09b5113767121f5e04a89cd4ddc94d825a2654bf8f2e')):
 f=doc(p,h);assert f['manifest']==ref(Path(f['manifest']['path']))
raw(H/'freeze-tool-return.json','3904c708726f63da204921c3a557525d8c3779ebb394318d8d5478946e237a7c')
raw(H/'independent-review/freeze-tool-return.json','35addef01ca07db1894b84653ff9527945f7e5cfb5b263852037d263b300eb58')
binding=doc(H/'boundary-bindings.draft.json','d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448')
base=doc(B/'boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
old=doc(B/'history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3')
hist=doc(H/'history-selection.json','d69aaa3ab42f600473dfd6dfee74bf1e6fa7a44ece6f68ee3a1a5b11c7d8cff4')
closure=doc(H/'finite-closure.json','0e1837b1792f29a42935bdcce7c09bb3287a86a7af58436363d57e6783a34cff')
config=doc(H/'configuration.final.json','d20f5afce72ec3fea5511b45514dfa1bc11a8119a515d366442b557ebce3ac39')
pending=doc(H/'configuration.pending.json','efd7e1600d8f10aa76e7d2a38a0ec9d752a4173480d710f16229ec16e93c8fe2')
sourcepath=H/'assemble-v4.py';raw(sourcepath,'f627d9807d6f5d5ba37e2a0a1ed630f7113cbe955b65b8b5d470f84246eefceb')
prefixpath=E/(P+'generation6-completed-history-prefix-v3/history.json')
prefix=doc(prefixpath,'e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5')
vectorpath=prefixpath.parent/'vectors.json';vectors=doc(vectorpath,'8f2fafc0d07114b59f3c99773dac89d65b02d150f5866e858cef312b9c1e2c69')
prefixpeerpath=E/(P+'generation6-completed-history-prefix-independent-v3/review.json')
prefixpeer=doc(prefixpeerpath,'9a764a80c7655789eb0244ea82f9f03b8bce9125d90dd852d4a720d930942517')
promotionpath=C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json'
promotion=doc(promotionpath,'184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79')
assert len(base)==len(binding)==17 and len(base['input_refs'])==7719
changed={'recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids'}
assert set(binding)==set(base)and all(binding[k]==base[k]for k in base if k not in changed)
assert prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False
assert prefix['proof_acceptance']is prefix['full_port_complete']is False
assert prefixpeer['source_metadata_review_passed']is True and prefixpeer['blocking_findings']==[]
assert prefixpeer['history']==ref(prefixpath)and prefixpeer['vectors']==ref(vectorpath)
assert vectors['history']==ref(prefixpath)and vectors['complete_for_future_admission']is False
jobs=prefix['jobs'];assert jobs==binding['post_disposition_jobs']==hist['jobs']and jobs[:7]==base['post_disposition_jobs']
assert [j['session_id']for j in jobs]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293]
leaders=list(old['leaders']);controls=set(base['all_known_control_pids']);assert len(leaders)==467 and len(controls)==42
for job in jobs[7:]:
 assert type(job['actual_command_count'])is int and job['actual_command_count']==len(job['receipt_refs'])and job['all_command_receipts_listed']is True
 for rr in job['receipt_refs']:leaders.append(readref(rr)['leader'])
 controls.update(job['control_pids'])
assert len(leaders)==585 and leaders==vectors['leaders']==hist['leaders']
assert len(controls)==59 and sorted(controls)==vectors['required_absent_pids']==prefix['all_known_control_pids']==binding['all_known_control_pids']==hist['control_pids']and 599 not in controls
assert hist['root_history_issued']is hist['complete_for_future_admission']is hist['current_process_absence_observed']is False
assert config['map_sources']==pending['map_sources']and len(config['map_sources'])==18
packet={r['path']:r['sha256']for r in config['packet_metadata']};assert len(packet)==len(config['packet_metadata'])==673
assert all(packet.get(r['path'])==r['sha256']for r in pending['packet_metadata'])
declarations=[('predecessor binding',base['input_refs']),('canonical promotion checked files',promotion['checked_files']),('completed prefix independent review',prefixpeer['checked_files'])]
explicit={str(p):checked[str(p)]for p in (B/'boundary-bindings.draft.json',B/'history-selection.json',prefixpath,vectorpath,prefixpeerpath,promotionpath,H/'configuration.pending.json',H/'configuration.final.json')}
maps=[]
for row in config['map_sources']:
 assert set(row)=={'descriptor','field'};r=row['descriptor'];value=readref(r);items=value[row['field']];assert isinstance(items,dict)
 declarations.append((r['path']+'#'+row['field'],items));explicit[r['path']]=r['sha256'];maps.append(dict(row,count=len(items)))
assert maps==closure['map_sources']
plan=readref(config['source_plan']);assert plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'
assert (plan['source_modules'],plan['expected_reuse'],plan['expected_fresh'],len(plan['source_inputs']))==(694,577,117,834)
declarations.append(('V12 source declarations',plan['source_inputs']))
raw(config['materializer']['path'],config['materializer']['sha256'])
reviews={}
for key in ('v12_root_review','v12_peer_review','materializer_root_review','materializer_peer_review'):
 rr=config[key];value=readref(rr);reviews[key]=value
 assert value['source_review_passed']is True and value['blocking_findings']==[]and value['proof_acceptance']is value['full_port_complete']is False
 declarations.append((rr['path'],value['checked_files']))
for rootkey,peerkey in (('v12_root_review','v12_peer_review'),('materializer_root_review','materializer_peer_review')):
 root,other=reviews[rootkey],reviews[peerkey];assert root['issuer']=='root'and other['reviewer']not in ('','root')
 assert root['checked_files'][config[peerkey]['path']]==config[peerkey]['sha256']
 assert utc(other['recorded_utc'])<=utc(root['recorded_utc'])<=utc(binding['recorded_utc'])
assert utc(reviews['v12_root_review']['recorded_utc'])<=utc(reviews['materializer_root_review']['recorded_utc'])
for key in ('source_plan','materializer',*reviews):r=config[key];explicit[r['path']]=r['sha256']
for r in list(descriptors(jobs))+config['packet_metadata']:
 raw(r['path'],r['sha256']);explicit[r['path']]=r['sha256']
explicit[str(sourcepath)]=checked[str(sourcepath)];declarations.append(('explicit finite source and control metadata',explicit))
pool=str(R/'rocq/AguaLArenaPoolCopy0.v');oldpool='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d';before=str(E/'pool-copy0-v6-qed-factor-source-v1/before.v')
computed={};projected=[]
for label,items in declarations:
 for p,h in items.items():
  assert isinstance(p,str)and p.startswith('/')and str(Path(p))==p and re.fullmatch('[0-9a-f]{64}',h)
  q=before if(p,h)==(pool,oldpool)else p
  if q!=p:projected.append({'declared_by':label,'from':p,'sha256':h,'to':q})
  assert q not in computed or computed[q]==h,(q,h);computed[q]=h
assert computed==binding['input_refs']and len(computed)==13200
assert projected==closure['historical_pair_projections']and len(projected)==10
assert computed[pool]=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
assert computed[str(R/'rocq/AguaLArenaPoolCopy0Loop.v')]=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
assert all(computed.get(before if(p,h)==(pool,oldpool)else p)==h for p,h in base['input_refs'].items())
ledger=doc(H/'metadata-read-ledger.json','d8a256a34fbd77b165f4e89b15262b9c65ea47196af6f598687ffc1155354ab6')
assert len(ledger['checked_metadata_files'])==1050
for p,row in ledger['checked_metadata_files'].items():assert len(raw(p,row['sha256']))==row['bytes']
assert hist['checked_metadata_files']=={p:r['sha256']for p,r in ledger['checked_metadata_files'].items()}
census=doc(H/'leaf-size-metadata-final.json','e0b2f5f2f81022cfd3af71152f7916ab0b16157becfe859f15cb86a9ddfcc227')
assert set(census['rows'])==set(computed);total=0
for p,row in census['rows'].items():
 path=Path(p);s=path.lstat();assert ident(s)==row and path.resolve()==path and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=256*2**20
 assert path.is_relative_to(R)or path.is_relative_to('/workspace/.proof-native')or path.is_relative_to('/workspace/.proof-linux')or p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
 for parent in path.parents:assert parent.resolve()==parent and stat.S_ISDIR(parent.lstat().st_mode)
 total+=s.st_size
assert total==census['total_input_bytes_stat_only']==closure['total_input_bytes_stat_only']==1930776005
assert len(computed)<16384 and total<=2*2**30
assert closure['metadata_count_cap']==16384 and closure['leaf_byte_cap']==256*2**20 and closure['total_byte_cap']==2*2**30
assert closure['configuration']==ref(H/'configuration.final.json')and closure['binding']==hist['binding']==peer['binding']==ref(H/'boundary-bindings.draft.json')
assert closure['history_selection']==ref(H/'history-selection.json')and closure['packet_metadata']==config['packet_metadata']
assert closure['root_must_establish_current_history_completeness']is True and closure['physical_payload_validator_unchanged']is True
# Root's retained tool history has no ordinary proof/audit/archive job after46293.
# Subsequent source generation, review and stat-only helpers confer no proof credit.
raw(Path(__file__).resolve())
out=C/(P+'boundary-selection-root-draft-review-v8.json');assert not out.exists()and str(out)not in computed
result={'schema':'persistent_string_promotion_boundary_selection_root_draft_review_v8','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'complete_finite_metadata_selection_reviewed_pending_quiescent_physical_capture','binding':ref(H/'boundary-bindings.draft.json'),'independent_review':ref(peerpath),'checked_files':dict(sorted(checked.items())),'input_count':13200,'total_input_bytes_stat_only':1930776005,'post_disposition_command_jobs':11,'declared_worker_groups':585,'declared_control_pids':59,'complete_selected_union_independently_reconstructed':True,'all_7719_prior_pins_preserved_under_exact_projection':True,'only_four_binding_fields_changed':True,'original_null_session_preserved':True,'source_prefix_incomplete_flags_preserved':True,'no_later_ordinary_jobs_since_session':46293,'history_completeness_basis':'root retained orchestration and actual tool history through this review; subsequent helpers were source/metadata-only','all_writers_must_be_quiescent_during_physical_capture':True,'actual_complete_closure_verified':False,'actual_full_preparation_accepted':False,'all_original_payloads_reread':False,'current_process_absence_observed':False,'physical_validator_modified':False,'gate_issued':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
assert utc(binding['recorded_utc'])<=utc(result['recorded_utc'])
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode();out.open('xb').write(b)
print(json.dumps({'root_review':str(out),'sha256':hashlib.sha256(b).hexdigest(),'checked_files':len(checked),'inputs':13200,'stat_bytes':total,'proof_acceptance':False,'full_port_complete':False}))
