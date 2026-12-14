"""Bounded canonical issuance metadata audit; no operational code is executed."""
import ast,copy,datetime,hashlib,json,math
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';R=C.parent.parent
G=E/'persistent-string-promotion-boundary-builder-root-source-v9'
H=E/'persistent-string-promotion-v13-g7-mat9-peer-held-v1';I=H/'independent-v1'
P=E/'persistent-string-promotion-v13-g7-mat9-resolved-source-v1/independent-v1'
O=E/'persistent-string-promotion-v13-g7-mat9-canonical-issuance-independent-v1'
PEER=C/'persistent-string-promotion-boundary-builder-independent-source-review-v9.json'
ROOT=C/'persistent-string-promotion-boundary-builder-root-source-review-v9.json'
checks=[];negatives=[];observed={};buffers={}
def sha(b):return hashlib.sha256(b).hexdigest()
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def strict(b):
 def pairs(rows):
  d={}
  for k,v in rows:
   if k in d:raise ValueError('duplicate key')
   d[k]=v
  return d
 def bad(x):raise ValueError('nonfinite JSON')
 def floating(x):
  v=float(x)
  if not math.isfinite(v):bad(x)
  return v
 return json.loads(b,object_pairs_hook=pairs,parse_constant=bad,parse_float=floating)
def read(p,h=None):
 p=str(p)
 if p in buffers:b=buffers[p]
 else:
  with open(p,'rb')as f:b=f.read(16*2**20+1)
  need(len(b)<=16*2**20,'bounded metadata '+p);buffers[p]=b;observed[p]=sha(b)
 if h:need(sha(b)==h,'authenticated '+p)
 return b
def doc(p,h=None):return strict(read(p,h))
def ref(p):return {'path':str(p),'sha256':observed[str(p)]}
def sized(p):return dict(ref(p),bytes=len(buffers[str(p)]))
def utc(s):
 v=datetime.datetime.fromisoformat(s)
 assert v.tzinfo is not None and v.utcoffset()==datetime.timedelta(0),'UTC zero offset'
 return v
def reject(name,call):
 try:call()
 except (AssertionError,ValueError,KeyError,TypeError):negatives.append(name)
 else:raise AssertionError('negative accepted: '+name)

peer=doc(PEER,'87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149')
root=doc(ROOT,'ad3dc387a9e1be4544c11e86cf0f50ef6f940cdf323eb10ce132c010c8e67400')
gen=doc(G/'generation.json','9c57028af34ec53a075a14f91935959d52daec64913c761d50f4a8c124068500')
receipt=doc(G/'issuance-tool-return.json','eaabfc90fde4627c88120894e37cb4bf5eb9db75d84e1151babfede361475533')
obs=doc(G/'source-observation.json','d6e1efebab1a0ad660541ddb9fa259cc5c5f91615fdc3df8a6f0e0a8a9ae5bdc')
obs_receipt=doc(G/'source-observation-tool-return.json')
held=doc(H/'independent-review.held.json','87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149')
review=doc(I/'review.json','6dc290f38a14212251e40155dae2802df013ef80328ab473e4e68cf72b0250a6')
pm=doc(H/'source-manifest.json','abaf81ca395609f60d1b0b7dcbdd4bc28f262b2c8b59430f0338e12ae47e9581')
pf=doc(H/'freeze.json','bec60d187763ef01c433e799bd7faa575814cd1f5cbfa16510014ac063eb83d1')
im=doc(I/'source-manifest.json','6b675ecac43d999deaa01f665500cfbbe6dba86dfb36973e8c789c10c24a6b43')
ifr=doc(I/'freeze.json','53d0f41426215ef9e677bc42a386c95da4bc96bf7241cd1790e5360d741d3379')
concrete=doc(P/'review.json','2a13f37f3f0b1683391b8aae375a2169aa30e6e99fcde7003817faa36bfb4a67')
scope=doc(P/'review-map-scope.json','4b76425373f8051a0dfa8b78066dbb0abfbe0fffe016a1e02f35a32ece8a980e')
oldroot=doc(C/'persistent-string-promotion-boundary-builder-root-source-review-v8.json','aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188')
issue_source=read(G/'issue.py');ast.parse(issue_source)
need(b"for p,v in observation['checked_source_metadata'].items()"in issue_source and b"for p,h in review['offline_audit_checked_files'].items()"in issue_source and b"for value in peer['offline_source_review_provenance'].values()"in issue_source,'static issuer source explicit finite map reads inspected')
need(b"'checked_files':{**peer['checked_files'],str(PEER):sha(held)}"in issue_source and b"peer_output=save(PEER,held);root_output=save(ROOT,encode(root))"in issue_source,'static issuer copies held peer and adds exactly actual peer pin')
need(buffers[str(PEER)]==buffers[str(H/'independent-review.held.json')] and len(buffers[str(PEER)])==8728 and len(buffers[str(ROOT)])==7643,'canonical peer whole bytes equal reviewed held record')
need(review['review_passed']is True and review['blocking_findings']==[] and review['check_count']==69 and review['negative_case_count']==17 and review['candidate']==ref(H/'independent-review.held.json'),'prior held69/17 review reused as authenticated metadata')
need(concrete['source_derivation_and_placement_review_passed']is True and concrete['check_count']==54 and scope['proposal_review_passed']is True and scope['check_count']==21,'prior concrete54 and map21 evidence authenticated without reexecution')
need(pm['held_record']==pf['held_record']==im['candidate']==ifr['candidate']==review['candidate'] and pm['independent_held_record_review']==ref(I/'review.json'),'parent and independent seals join same held candidate/review')
need(pf['source_manifest']==sized(H/'source-manifest.json') and ifr['source_manifest']==sized(I/'source-manifest.json') and im['selected_review']==ifr['selected_review']==sized(I/'review.json'),'exact manifest/freezes join prior review')

# Reconstruct the source issuer's preissuance read domain from its explicit
# input maps. The35 inherited observation leaves are not rehashed here.
expected_hashes={p:v['sha256']for p,v in obs['checked_source_metadata'].items()}
def merge(m):
 for p,h in m.items():
  assert p not in expected_hashes or expected_hashes[p]==h,'conflicting inherited pin'
  expected_hashes[p]=h
merge({str(p):observed[str(p)]for p in [G/'source-observation.json',H/'source-manifest.json',H/'freeze.json',I/'source-manifest.json',I/'freeze.json',I/'review.json',H/'independent-review.held.json']})
merge(review['offline_audit_checked_files'])
merge({v['path']:v['sha256']for v in peer['offline_source_review_provenance'].values()})
need(len(expected_hashes)==53,'explicit issuer input unions deduplicate to53')
extra=set(expected_hashes)-set(obs['checked_source_metadata'])
need(len(extra)==18,'53 preissuance metadata pins comprise35 prior plus18 extra audit pins')
for p in sorted(extra):read(p,expected_hashes[p])
for d in peer['offline_source_review_provenance'].values():
 if d['path']not in buffers and d['path']not in obs['checked_source_metadata']:read(d['path'],d['sha256'])
need({p:v['sha256']for p,v in gen['checked_source_metadata'].items()}==expected_hashes,'generation exact53 preissuance hash domain')
need(all(gen['checked_source_metadata'][p]==v for p,v in obs['checked_source_metadata'].items()),'all35 prior observed lengths/hashes conserved')
need(all(gen['checked_source_metadata'][p]=={'sha256':observed[p],'bytes':len(buffers[p])}for p in extra),'all18 added audit metadata observed lengths/hashes match')
need(str(PEER)not in expected_hashes and str(ROOT)not in expected_hashes and str(G/'generation.json')not in expected_hashes,'new outputs are correctly absent from preissuance read domain')

source={'path':str(E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'),'sha256':'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c'}
need(peer['source']==root['source']==gen['source']==obs['source']==source and concrete['source']==dict(source,bytes=62250),'MAT9 source descriptor joins sealed actual source evidence')
need(peer['checked_files']==scope['proposed_direct_peer_map']==obs['direct_source_map'] and len(peer['checked_files'])==28,'exact28 direct map joins sealed finite review and root observation')
need(obs['schema']=='promotion_v13_mat9_root_direct_source_observation_v1' and obs['issuer']=='root' and obs['source_review_passed']is True and obs['blocking_findings']==[],'actual source observation identity and pass')
need(obs['metadata_file_count']==35==len(obs['checked_source_metadata']) and obs['metadata_bytes']==7532255==sum(v['bytes']for v in obs['checked_source_metadata'].values()),'prior source35 observation count and bytes reconcile')
need(obs['concrete_source_review']==ref(P/'review.json') and obs['independent_map_review']==ref(P/'review-map-scope.json'),'root observation joins prior concrete/map reviews')
need(obs['all_other_source_bytes_preserved']is True and obs['old_complete_review_maps_retained_in_old_SC']is True and obs['old15721_selection_still_required']is True and obs['nested_combined901_and_historical_source_obligations_unchanged']is True,'observation preserves source and historical obligations')
need(obs['direct_new_pairs_count']==7 and obs['direct_new_pair_bytes']==1084993,'qualified known delta7/1084993 conserved')
need(obs_receipt['tool']=='exec_command' and obs_receipt['result']['chunk_id']=='79fa73' and obs_receipt['result']['exit_code']==0 and 'session_id'not in obs_receipt['result'],'actual synchronous35-source observation receipt')
need(obs_receipt['arguments']=={'cmd':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B verification/cloud/evidence/persistent-string-promotion-boundary-builder-root-source-v9/observe.py','workdir':str(R),'max_output_tokens':2500},'exact observation argv/workdir')
o=strict(obs_receipt['result']['output']);need(o['source_observation']==sized(G/'source-observation.json') and o['metadata_files']==35 and o['metadata_bytes']==7532255 and o['canonical_reviews_issued']is False and o['full_port_complete']is False,'observation stdout joins authenticated metadata only')

root_keys={'actual_full_preparation_accepted','all_bytes_outside_six_source_descriptors_unchanged','blocking_findings','checked_files','compiler_launch_authorized','execution_authorization','full_port_complete','gate_issued','independent_source_review','issuer','offline_source_review_provenance','old15721_and_complete_historical_maps_still_required','only_changed_source_refs','output_generation','proof_acceptance','recorded_utc','runtime_admission','schema','source','source_review_passed'}
gen_keys={'blocking_findings','canonical_peer','canonical_root','canonical_source_reviews_issued','checked_source_metadata','execution_authorization','final_U_K_R_fit_established','full_port_complete','held_peer','held_peer_record_review','issuer','materializer_or_provider_executed','metadata_bytes','metadata_file_count','new_complete_selection_generated','peer_checked_file_count','proof_acceptance','recorded_utc','root_checked_file_count','root_direct_source_observation','runtime_admission','schema','selected_payload_capture_or_stat_performed','source','source_review_passed'}
false=('execution_authorization','runtime_admission','proof_acceptance','full_port_complete')
provenance={'held_peer_record_review':ref(I/'review.json'),'held_peer_source_freeze':ref(H/'freeze.json'),'root_direct_source_observation':ref(G/'source-observation.json')}
def validate(r,p,g,rc):
 assert set(r)==root_keys and len(r)==20 and r['schema']==oldroot['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v8'
 assert set(g)==gen_keys and len(g)==26 and g['schema']=='promotion_v13_mat9_canonical_source_review_issuance_v1'
 assert p==held and p['schema']=='persistent_string_promotion_boundary_builder_independent_source_review_v8'
 assert r['issuer']==g['issuer']=='root' and r['source_review_passed']is g['source_review_passed']is True and r['blocking_findings']==g['blocking_findings']==[]
 assert all(x[k]is False for x in (r,p,g)for k in false)
 assert all(r[k]is False for k in ('actual_full_preparation_accepted','gate_issued','compiler_launch_authorized'))
 assert all(g[k]is False for k in ('materializer_or_provider_executed','selected_payload_capture_or_stat_performed','new_complete_selection_generated','final_U_K_R_fit_established'))
 assert g['canonical_source_reviews_issued']is True
 assert r['source']==p['source']==g['source']==source
 assert r['independent_source_review']==ref(PEER)
 expected={**p['checked_files'],str(PEER):observed[str(PEER)]}
 assert r['checked_files']==expected and len(expected)==29 and str(ROOT)not in expected
 assert all(d['path']not in expected for d in [*p['offline_source_review_provenance'].values(),*provenance.values()])
 assert r['offline_source_review_provenance']==provenance
 assert r['only_changed_source_refs']==['helper','plan','outer','guard','source_root','source_peer']
 assert r['all_bytes_outside_six_source_descriptors_unchanged']is True and r['old15721_and_complete_historical_maps_still_required']is True
 assert r['output_generation']=='persistent-string-promotion-boundary-bindings-v10'
 assert utc(p['recorded_utc'])<=utc(r['recorded_utc']) and utc(obs['recorded_utc'])<=utc(r['recorded_utc']) and r['recorded_utc']==g['recorded_utc']
 assert g['canonical_peer']==sized(PEER) and g['canonical_root']==sized(ROOT) and g['held_peer']==ref(H/'independent-review.held.json') and g['held_peer_record_review']==ref(I/'review.json') and g['root_direct_source_observation']==ref(G/'source-observation.json')
 assert g['metadata_file_count']==53==len(g['checked_source_metadata']) and g['metadata_bytes']==7676463==sum(v['bytes']for v in g['checked_source_metadata'].values())
 assert all(set(v)=={'sha256','bytes'} and type(v['bytes'])is int and 0<=v['bytes']<=16*2**20 for v in g['checked_source_metadata'].values())
 assert {k:v['sha256']for k,v in g['checked_source_metadata'].items()}==expected_hashes
 assert g['peer_checked_file_count']==28 and g['root_checked_file_count']==29
 assert rc['tool']=='exec_command' and rc['result']['chunk_id']=='d5e000' and rc['result']['exit_code']==0 and 'session_id'not in rc['result']
 assert rc['arguments']=={'cmd':'/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B verification/cloud/evidence/persistent-string-promotion-boundary-builder-root-source-v9/issue.py','workdir':str(R),'max_output_tokens':2500}
 out=strict(rc['result']['output'])
 assert out=={'generation':sized(G/'generation.json'),'canonical_peer':sized(PEER),'canonical_root':sized(ROOT),'metadata_files':53,'metadata_bytes':7676463,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
validate(root,peer,gen,receipt)
need(True,'exact actual schemas/maps/chronology/flags/issuance receipt predicate passed')
need(all(obs[k]is False for k in false) and all(obs[k]is False for k in ('canonical_peer_or_root_issued','new_current_SC_or_payload_identity_or_absence_observed','materializer_or_provider_executed','final_U_K_R_fit_established')),'prior observation does not grant runtime or new selection authority')

cases=[('root schema',0,lambda x:x.update(schema='wrong')),('root extra field',0,lambda x:x.update(extra=False)),('root missing source',0,lambda x:x.pop('source')),('root issuer',0,lambda x:x.update(issuer='peer')),('sourcepass integer',0,lambda x:x.update(source_review_passed=1)),('blocker',0,lambda x:x.update(blocking_findings=['fixture'])),('wrong peer pin',0,lambda x:x['checked_files'].__setitem__(str(PEER),'0'*64)),('missing source',0,lambda x:x['checked_files'].pop(source['path'])),('root self extra',0,lambda x:x['checked_files'].__setitem__(str(ROOT),'0'*64)),('offline extra',0,lambda x:x['checked_files'].__setitem__(str(H/'freeze.json'),'0'*64)),('wrong peer ref',0,lambda x:x['independent_source_review'].__setitem__('sha256','0'*64)),('output generation',0,lambda x:x.update(output_generation='wrong')),('nonUTC',0,lambda x:x.update(recorded_utc='2026-12-14T16:05:37.656161+01:00')),('chronology',0,lambda x:x.update(recorded_utc='2020-01-01T00:00:00+00:00')),('root provenance extra',0,lambda x:x['offline_source_review_provenance'].__setitem__('extra',ref(ROOT))),('generation schema',2,lambda x:x.update(schema='wrong')),('generation extra',2,lambda x:x.update(extra=False)),('generation domain',2,lambda x:x['checked_source_metadata'].pop(next(iter(expected_hashes)))),('generation sum',2,lambda x:x.update(metadata_bytes=7676464)),('generation count',2,lambda x:x.update(metadata_file_count=54)),('canonical peer descriptor',2,lambda x:x['canonical_peer'].__setitem__('bytes',8729)),('generation chronology',2,lambda x:x.update(recorded_utc='2020-01-01T00:00:00+00:00')),('receipt session',3,lambda x:x['result'].__setitem__('session_id',1)),('receipt exit',3,lambda x:x['result'].__setitem__('exit_code',1)),('receipt argv',3,lambda x:x['arguments'].__setitem__('cmd','wrong')),('receipt stdout',3,lambda x:x['result'].__setitem__('output','{}')),('peer extra',1,lambda x:x.update(extra=False))]
for side in (0,1,2):
 for k in false:cases.append(('authority '+str(side)+' '+k,side,lambda x,k=k:x.__setitem__(k,True)))
for name,index,change in cases:
 args=copy.deepcopy([root,peer,gen,receipt]);change(args[index]);reject(name,lambda args=args:validate(*args))
for b in [b'{"a":1,"a":2}',b'{"a":NaN}',b'{"a":Infinity}',b'{"a":1e10000}']:reject('strict JSON '+b.decode(),lambda b=b:strict(b))

active={str(PEER):observed[str(PEER)],str(ROOT):observed[str(ROOT)]}
result={'schema':'promotion_v13_g7_mat9_canonical_issuance_independent_review_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','issuance_review_passed':True,'blocking_findings':[],'canonical_peer':sized(PEER),'canonical_root':sized(ROOT),'generation':sized(G/'generation.json'),'source':source,
 'checked_files':active,'offline_audit_checked_files':dict(sorted((p,h)for p,h in observed.items()if p not in active)),
 'check_count':len(checks),'checks':checks,'negative_case_count':len(negatives),'negative_cases':negatives,'peer_map_count':28,'root_map_count':29,'preissuance_metadata_count':53,'prior_observation_metadata_count':35,'new_preissuance_audit_metadata_count':18,'preissuance_metadata_bytes':7676463,
 'scope':'Canonical issuance metadata audit only. Reuses sealed held69/17, concrete54 and map21 evidence. Exact source53 map union is derived from explicit issuer reads and authenticated prior maps;35 inherited source leaves and28/900 source closures are not rescanned. No operational code imported or executed.',
 'old15721_and_complete_historical_maps_still_required':True,'nested_combined901_contract_unchanged':True,'complete_future_SC_or_phase_fit_established':False,'canonical_records_written_by_this_audit':False,'operational_module_imported_or_executed':False,'selected_payloads_read_or_statted':False,'full_preparation_accepted':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False}
b=(json.dumps(result,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
with (O/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(O/'review.json'),'sha256':sha(b),'bytes':len(b)},'checks':len(checks),'negative_cases':len(negatives),'bounded_metadata_pins':len(observed),'full_port_complete':False},sort_keys=True))
