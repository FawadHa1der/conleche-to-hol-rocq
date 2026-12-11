"""Independent bounded metadata reconstruction; no assembler import or execution."""
import ast,copy,datetime,hashlib,json,re,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-selection-v9-draft';O=H/'independent-review'
MAX_META=16*2**20;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30;MAX_FILES=16384
checked={};reconstruction_reads={};checks=[]
def need(c,label):
 if not c:raise AssertionError(label)
 checks.append(label)
def strict(raw):
 def pairs(items):
  result={}
  for k,v in items:
   if k in result:raise ValueError('duplicate JSON key')
   result[k]=v
  return result
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda _:(_ for _ in ()).throw(ValueError('nonfinite JSON')))
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'))==json.dumps(b,sort_keys=True,separators=(',',':'))
def sha(raw):return hashlib.sha256(raw).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def identity(s):return {k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
def descriptor(v):
 need(type(v)is dict and set(v)=={'path','sha256'},'closed descriptor')
 need(type(v['path'])is str and Path(v['path']).is_absolute()and '..'not in Path(v['path']).parts,'absolute descriptor')
 need(type(v['sha256'])is str and re.fullmatch('[0-9a-f]{64}',v['sha256'])is not None,'full SHA256 descriptor')
 return v['path'],v['sha256']
POOL=str(R/'rocq/AguaLArenaPoolCopy0.v');LOOP=str(R/'rocq/AguaLArenaPoolCopy0Loop.v')
PY_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
PROJECT={
 (POOL,'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'):str(E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'),
 (POOL,'51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'):str(E/'pool-copy0-v6-qed-factor-source-v1/before.v'),
 (LOOP,'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),
 (str(E/'persistent-string-promotion-boundary-selection-root-review-v6/review.py'),'580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'):str(E/'persistent-string-promotion-capture-v7-census-refusal-v1/root-selection-review-colliding-source.py'),
 (PY_ALIAS,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'):PY_ALIAS+'.12'}
def projected(p,h):return PROJECT.get((p,h),p)
def read(v,reconstruct=False):
 name,want=descriptor(v);p=Path(projected(name,want))
 need(p.is_relative_to(R)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'bounded metadata domain')
 need(p.suffix in ('.json','.py','.md','.txt','.diff','.v','.sh'),'metadata suffix only')
 need(p!=E/'persistent-string-promotion-boundary-selection-v7-draft/finite-metadata-closure.json','oversized historical report not opened')
 a=p.lstat();need(stat.S_ISREG(a.st_mode)and a.st_nlink==1 and a.st_size<=MAX_META and p.resolve()==p,'canonical bounded metadata leaf')
 raw=p.read_bytes();need(identity(a)==identity(p.lstat())and sha(raw)==want,'stable exact bounded metadata bytes')
 need(str(p)not in checked or checked[str(p)]==want,'repeated metadata pin stable');checked[str(p)]=want
 if reconstruct:reconstruction_reads[str(p)]={'sha256':want,'bytes':len(raw)}
 return raw
def doc(v,reconstruct=False):return strict(read(v,reconstruct))
def descend(v):
 if type(v)is dict:
  if set(v)=={'path','sha256'}:yield v
  else:
   for child in v.values():yield from descend(child)
 elif type(v)is list:
  for child in v:yield from descend(child)
def utc(s):
 need(type(s)is str and s.endswith(('Z','+00:00')),'explicit UTC')
 t=datetime.datetime.fromisoformat(s.replace('Z','+00:00'));need(t.utcoffset()==datetime.timedelta(0),'zero UTC offset');return t
BASE=ref(E/'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac')
OLD=ref(E/'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json','999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3')
PREFIX=ref(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/history.json','e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5')
VECTORS=ref(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/vectors.json','8f2fafc0d07114b59f3c99773dac89d65b02d150f5866e858cef312b9c1e2c69')
PEER=ref(E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v3/review.json','9a764a80c7655789eb0244ea82f9f03b8bce9125d90dd852d4a720d930942517')
PROMOTION=ref(C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json','184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79')
PENDING=ref(H/'configuration.pending.json','efd7e1600d8f10aa76e7d2a38a0ec9d752a4173480d710f16229ec16e93c8fe2')
ANCHORS={
 'source_plan':ref(C/'persistent-string-promotion-launcher-candidate-v12.json','23e6b1b3ca3450ba76c289eac30a9ed2038f59e538bc118dc6ad471b03514d76'),
 'v12_root_review':ref(C/'persistent-string-promotion-recovery-root-source-review-v12.json','275c1fe996106d273148aab408657874820355b7af953af25e5982dd7cabf6b6'),
 'v12_peer_review':ref(C/'persistent-string-promotion-recovery-independent-source-review-v12.json','ff016ad88ab986accb09ba7dd21b7ee880de882b3ff6eba0739c16cbb0a16398'),
 'materializer':ref(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py','428479310665bb196248277517a1f689094603b645132fd2056188c3db226f2d'),
 'materializer_root_review':ref(C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json','054d13424e98471c11ba4c73a3cd4b3f4d17ace1e062a6703d33b63bd781daf0'),
 'materializer_peer_review':ref(C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json','aee31fc0a3bb8f63c88936a1618fcae4a9aa0612081b8b27ecbbed911765a4da')}
SCHEMAS={
 'v12_root_review':'persistent_string_promotion_recovery_root_source_review_v12',
 'v12_peer_review':'persistent_string_promotion_recovery_independent_source_review_v12',
 'materializer_root_review':'persistent_string_promotion_boundary_builder_root_source_review_v7',
 'materializer_peer_review':'persistent_string_promotion_boundary_builder_independent_source_review_v7'}
SOURCE=ref(H/'assemble-v4.py','f627d9807d6f5d5ba37e2a0a1ed630f7113cbe955b65b8b5d470f84246eefceb')
SESSIONS=[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293]
def run(inputs):
 need(set(inputs)=={'configuration','binding','history_selection','finite_closure','author_manifest','author_freeze','author_freeze_tool_return'},'closed independent review inputs')
 need(inputs['configuration']['path']==str(H/'configuration.final.json'),'final configuration path')
 config=doc(inputs['configuration'],True);pending=doc(PENDING,True)
 need(set(config)=={'schema','map_sources','packet_metadata','source_plan','v12_root_review','v12_peer_review','materializer','materializer_root_review','materializer_peer_review','history_completeness_basis'},'closed concrete configuration')
 need(config['schema']=='persistent_string_promotion_selection_v9_configuration_v1','configuration schema')
 need(config['history_completeness_basis']=='root must independently establish no later ordinary jobs before admission','future root completeness remains an obligation')
 need(all(config[k]==v for k,v in ANCHORS.items()),'all six exact final anchors')
 need(same(config['map_sources'],pending['map_sources'])and len(config['map_sources'])==18,'all18 finite map source declarations conserved')
 packet={r['path']:r['sha256']for r in config['packet_metadata']}
 need(len(packet)==len(config['packet_metadata'])and all(packet.get(r['path'])==r['sha256']for r in pending['packet_metadata']),'all pending metadata descriptors conserved without duplicate paths')
 base,old,prefix,vectors,peer,promotion=[doc(r,True)for r in (BASE,OLD,PREFIX,VECTORS,PEER,PROMOTION)]
 need(len(base)==17 and len(base['input_refs'])==7719,'exact predecessor17fields7719pins')
 need(prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False and prefix['proof_acceptance']is prefix['full_port_complete']is False,'prefix remains source candidate and incomplete')
 need(peer['source_metadata_review_passed']is True and peer['blocking_findings']==[]and peer['history']==PREFIX and peer['vectors']==VECTORS,'prefix has exact independent metadata review')
 jobs=prefix['jobs'];need(len(jobs)==11 and same(jobs[:7],base['post_disposition_jobs']),'all seven old jobs field-equivalent')
 need([j['session_id']for j in jobs]==SESSIONS and jobs[3]['session_id']is None,'exact ordered11jobs preserve null session')
 need(vectors['history']==PREFIX and vectors['complete_for_future_admission']is False,'vectors do not issue future authority')
 leaders=copy.deepcopy(old['leaders']);controls=set(base['all_known_control_pids']);receipt_count=0
 for j in jobs[7:]:
  need(type(j['actual_command_count'])is int and len(j['receipt_refs'])==j['actual_command_count']and j['all_command_receipts_listed']is True,'complete receipt vector')
  for rr in j['receipt_refs']:leaders.append(doc(rr,True)['leader']);receipt_count+=1
  controls.update(j['control_pids'])
 need(receipt_count==118 and len(leaders)==585 and same(leaders,vectors['leaders']),'old467 plus118 exact retained leaders')
 need(sorted(controls)==prefix['all_known_control_pids']==vectors['required_absent_pids']and len(controls)==59 and 599 not in controls,'exact59controls and shared599 excluded')
 need(promotion['canonical_promotion_executed']is True and promotion['all_694_v7_current_source_pins_match']is True and promotion['canonical_source']==ref(POOL,'809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'),'current promoted Pool descriptor')
 need(promotion['proof_acceptance']is promotion['full_port_complete']is promotion['usable_as_origin']is False,'source promotion confers no proof authority')
 declarations=[('predecessor binding',base['input_refs']),('canonical promotion checked files',promotion['checked_files']),('completed prefix independent review',peer['checked_files'])]
 explicit={r['path']:r['sha256']for r in (BASE,OLD,PREFIX,VECTORS,PEER,PROMOTION,PENDING,inputs['configuration'])};map_refs=[]
 for item in config['map_sources']:
  need(set(item)=={'descriptor','field'},'closed finite map declaration');value=doc(item['descriptor'],True);items=value[item['field']];need(type(items)is dict,'declared map type')
  declarations.append((item['descriptor']['path']+'#'+item['field'],items));explicit[item['descriptor']['path']]=item['descriptor']['sha256'];map_refs.append({'descriptor':item['descriptor'],'field':item['field'],'count':len(items)})
 plan=doc(ANCHORS['source_plan'],True);need(plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'and plan['source_modules']==694 and plan['expected_reuse']==577 and plan['expected_fresh']==117,'exact694/577/117 current plan')
 declarations.append(('V12 source declarations',plan['source_inputs']));read(ANCHORS['materializer'],True)
 reviews={k:doc(ANCHORS[k],True)for k in SCHEMAS}
 for k,v in reviews.items():
  need(v['schema']==SCHEMAS[k]and v['source_review_passed']is True and v['blocking_findings']==[]and v['proof_acceptance']is v['full_port_complete']is False,'exact cleared source-review role '+k)
  if k.endswith('_root_review'):need(v['issuer']=='root','root issuer '+k)
  else:need(type(v['reviewer'])is str and v['reviewer']not in ('','root'),'independent peer '+k)
  declarations.append((ANCHORS[k]['path'],v['checked_files']))
 for root,pr,src in [('v12_root_review','v12_peer_review','source_plan'),('materializer_root_review','materializer_peer_review','materializer')]:
  need(reviews[root]['independent_source_review']==ANCHORS[pr],'exact independent review descriptor '+root)
  need(all(reviews[root]['checked_files'].get(ANCHORS[k]['path'])==ANCHORS[k]['sha256']for k in (pr,src)),'root checked source and exact peer '+root)
 for v in ANCHORS.values():explicit[v['path']]=v['sha256']
 for v in descend(jobs):read(v,True);explicit[v['path']]=v['sha256']
 for v in config['packet_metadata']:read(v,True);explicit[v['path']]=v['sha256']
 read(SOURCE);explicit[SOURCE['path']]=SOURCE['sha256'];declarations.append(('explicit finite source and control metadata',explicit))
 pins={};projections=[]
 for label,items in declarations:
  for name,digest in items.items():
   descriptor(ref(name,digest));q=projected(name,digest)
   if q!=name:projections.append({'declared_by':label,'from':name,'sha256':digest,'to':q})
   need(q not in pins or pins[q]==digest,'no conflicting selected hash');pins[q]=digest
 need(len(pins)<MAX_FILES,'one generated history slot reserved under16384')
 need(pins.get(POOL)=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'and pins.get(LOOP)=='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6','current canonical source labels selected')
 need(all(str(E/'persistent-string-promotion-boundary-bindings-v7'/n)not in pins for n in ('preparation-result.json','post-disposition-history.json','root-one-shot-gate.json')),'future runtime artifacts excluded')
 binding=doc(inputs['binding']);history=doc(inputs['history_selection']);closure=doc(inputs['finite_closure'])
 need(set(binding)==set(base)and len(binding)==17,'exact17 binding field schema')
 expected=copy.deepcopy(base);expected.update(recorded_utc=binding['recorded_utc'],input_refs=dict(sorted(pins.items())),post_disposition_jobs=jobs,all_known_control_pids=sorted(controls))
 need(same(binding,expected),'complete binding reconstructed with only four allowed field changes')
 stamp=utc(binding['recorded_utc'])
 for v in (base,promotion,*reviews.values()):need(utc(v['recorded_utc'])<=stamp,'binding follows bound metadata')
 for root,pr in [('v12_root_review','v12_peer_review'),('materializer_root_review','materializer_peer_review')]:need(utc(reviews[pr]['recorded_utc'])<=utc(reviews[root]['recorded_utc'])<=stamp,'peer root binding chronology')
 need(utc(reviews['v12_root_review']['recorded_utc'])<=utc(reviews['materializer_root_review']['recorded_utc']),'MAT root follows exact V12 root')
 need(history['schema']=='persistent_string_promotion_v12_actual_history_metadata_selection_v1'and history['binding']==inputs['binding'],'exact companion schema and binding')
 need(same(history['jobs'],jobs)and same(history['leaders'],leaders)and history['control_pids']==sorted(controls),'full companion vectors match independent reconstruction')
 need(history['leader_count']==585 and history['control_count']==59 and history['post_disposition_sessions']==sorted(s for s in SESSIONS if s is not None),'companion counts and positive sessions')
 need(history['source_history_support']==PREFIX and history['source_vectors_support']==VECTORS and history['source_peer']==PEER,'exact companion prefix support')
 need(all(history[k]is False for k in ('root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','proof_acceptance','full_port_complete')),'companion has no future admission or proof authority')
 need(history['checked_metadata_files']=={p:v['sha256']for p,v in reconstruction_reads.items()},'complete companion metadata-read map reconstructed')
 need(closure['configuration']==inputs['configuration']and closure['binding']==inputs['binding']and closure['history_selection']==inputs['history_selection']and closure['base_binding']==BASE,'closure binds exact final configuration and artifacts')
 need(closure['map_sources']==map_refs and closure['packet_metadata']==config['packet_metadata']and closure['source_plan']==ANCHORS['source_plan']and closure['source_reviews']=={k:ANCHORS[k]for k in SCHEMAS},'all finite closure declaration provenance exact')
 need(same(closure['historical_pair_projections'],projections),'entire ordered projection ledger exact')
 ledger=doc(closure['metadata_read_ledger']);need(ledger['checked_metadata_files']==reconstruction_reads and ledger['metadata_leaf_limit_bytes']==MAX_META,'complete exact metadata read ledger reconstructed')
 census=doc(closure['stat_census']);rows=census['rows'];need(set(rows)==set(pins)and census['input_count']==len(pins),'complete stat declaration rows')
 total=sum(v['size']for v in rows.values());need(total==census['total_input_bytes_stat_only']==closure['total_input_bytes_stat_only']and total<=MAX_TOTAL,'complete declared stat sum under2GiB')
 need(all(type(v['size'])is int and 0<=v['size']<=MAX_LEAF and stat.S_ISREG(v['mode'])and v['nlink']==1 for v in rows.values()),'all declared leaves regular singlelink and under256MiB')
 need(closure['input_count']==len(pins)and closure['metadata_count_cap']==MAX_FILES and closure['leaf_byte_cap']==MAX_LEAF and closure['total_byte_cap']==MAX_TOTAL and closure['metadata_leaf_byte_cap']==MAX_META,'count and all byte ceilings exact')
 need((closure['ordinary_history_jobs'],closure['declared_worker_groups'],closure['declared_control_pids'])==(11,585,59),'closure exact history counts')
 need(all(closure[k]is True for k in ('all7719predecessor_pins_conserved_after_exact_projection','all_declared_maps_included_after_exact_projection','physical_payload_validator_unchanged','root_must_establish_current_history_completeness','prepared_history_will_use_binding_timestamp')),'closure limited-scope obligations retained')
 need(all(closure[k]is False for k in ('proof_acceptance','full_port_complete')),'closure has no proof authority')
 # Selected leaves are stat only. Their contents are never opened by this loop.
 for name,want in rows.items():
  p=Path(name);s=p.lstat();need(identity(s)==want and p.resolve()==p,'selected leaf exact retained stat identity')
  need(p.is_relative_to(R)or p.is_relative_to(Path('/workspace/.proof-native'))or p.is_relative_to(Path('/workspace/.proof-linux'))or name==PY_ALIAS+'.12','selected leaf physical domain')
  for parent in p.parents:need(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve()==parent,'canonical selected directory ancestor')
 manifest=doc(inputs['author_manifest']);freeze=doc(inputs['author_freeze']);raw_return=doc(inputs['author_freeze_tool_return'])
 return {'schema':'persistent_string_promotion_selection_v9_independent_details_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'metadata_review_passed':True,'blocking_findings':[],'input_count':len(pins),'total_stat_bytes':total,'original_input_count':7719,'ordinary_jobs':11,'leaders':585,'controls':59,'new_receipt_metadata':receipt_count,'metadata_read_ledger_count':len(reconstruction_reads),'all7719predecessor_pins_conserved_after_exact_projection':True,'complete_selected_union_reconstructed':True,'exact_five_projection_routes':True,'applied_projection_declarations':len(projections),'applied_unique_projection_pairs':len({(v['from'],v['sha256'])for v in projections}),'all_source_and_history_chronology_checked':True,'full_selected_leaf_stat_census_performed':True,'selected_payload_contents_read':False,'actual_prepare_executed':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False,'checks_passed':len(checks),'checks_unique':list(dict.fromkeys(checks)),'checked_files':checked,'inputs':inputs,'source':SOURCE,'review_source':ref(Path(__file__),sha(Path(__file__).read_bytes())),'author_seal_shape':{'manifest_keys':list(manifest),'freeze_keys':list(freeze),'tool_return_keys':list(raw_return)}}
if __name__=='__main__':
 need(len(sys.argv)==2,'exact input argument');p=Path(sys.argv[1]);need(p==O/'review-inputs.json','owned concrete input file')
 raw=p.read_bytes();need(len(raw)<=MAX_META,'bounded review inputs');inputs=strict(raw)
 result=run(inputs);checked[str(p)]=sha(raw);checked[str(Path(__file__))]=sha(Path(__file__).read_bytes())
 out=O/'final-review-details.json';encoded=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
 with out.open('xb')as f:f.write(encoded)
 print(json.dumps({'path':str(out),'sha256':sha(encoded),'bytes':len(encoded),'input_count':result['input_count'],'total_stat_bytes':result['total_stat_bytes'],'checked_files':len(checked),'checks_passed':result['checks_passed']},sort_keys=True))
