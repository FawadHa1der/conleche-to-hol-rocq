"""Finite V12 boundary selection: bounded metadata reads and stat-only payload census.

Draft assembly is not root admission. Retained declaration maps remain untouched;
only the five exact historical path/digest pairs below receive physical projection.
No prepare, capture, scan, compiler, lock acquisition or proof operation is called.
"""
import copy,datetime,hashlib,json,math,re,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
MAX_FILES=16384;MAX_METADATA=16*2**20;MAX_LEAF=256*2**20;MAX_TOTAL=2*2**30
IDENTITY=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')
BASE={'path':str(E/'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'),'sha256':'901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac'}
OLD_HISTORY={'path':str(E/'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json'),'sha256':'999e6049c5150e82ebf307b423ebbb3f2952a6f4d8435b70e16cbea17e0128a3'}
PREFIX={'path':str(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/history.json'),'sha256':'e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5'}
VECTORS={'path':str(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/vectors.json'),'sha256':'8f2fafc0d07114b59f3c99773dac89d65b02d150f5866e858cef312b9c1e2c69'}
PREFIX_PEER={'path':str(E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v3/review.json'),'sha256':'9a764a80c7655789eb0244ea82f9f03b8bce9125d90dd852d4a720d930942517'}
PROMOTION={'path':str(C/'pool-copy0-v6-qed-factor-canonical-source-promotion-v1.json'),'sha256':'184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79'}
CONFIG_BASE={'path':str(D/'configuration.pending.json'),'sha256':'efd7e1600d8f10aa76e7d2a38a0ec9d752a4173480d710f16229ec16e93c8fe2'}
FINAL_PATHS={
 'source_plan':C/'persistent-string-promotion-launcher-candidate-v12.json',
 'v12_root_review':C/'persistent-string-promotion-recovery-root-source-review-v12.json',
 'v12_peer_review':C/'persistent-string-promotion-recovery-independent-source-review-v12.json',
 'materializer':E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py',
 'materializer_root_review':C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json',
 'materializer_peer_review':C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json',
}
REVIEW_SCHEMAS={
 'v12_root_review':'persistent_string_promotion_recovery_root_source_review_v12',
 'v12_peer_review':'persistent_string_promotion_recovery_independent_source_review_v12',
 'materializer_root_review':'persistent_string_promotion_boundary_builder_root_source_review_v7',
 'materializer_peer_review':'persistent_string_promotion_boundary_builder_independent_source_review_v7',
}
POOL=str(R/'rocq/AguaLArenaPoolCopy0.v');LOOP=str(R/'rocq/AguaLArenaPoolCopy0Loop.v')
CURRENT_POOL='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'
CURRENT_LOOP='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
PY_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3';PY_CANONICAL=PY_ALIAS+'.12'
PROJECT={
 (POOL,'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'):str(E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'),
 (POOL,'51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'):str(E/'pool-copy0-v6-qed-factor-source-v1/before.v'),
 (LOOP,'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),
 (str(E/'persistent-string-promotion-boundary-selection-root-review-v6/review.py'),'580877dc857fad4731279903a903574911ef9464bcba49438c838f5859960ad5'):str(E/'persistent-string-promotion-capture-v7-census-refusal-v1/root-selection-review-colliding-source.py'),
 (PY_ALIAS,'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'):PY_CANONICAL,
}
SESSIONS=[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293]
FALSE={'execution_authorization':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'current_process_absence_observed':False,'proof_acceptance':False,'full_port_complete':False}
def need(value,message):
 if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def strict(raw):
 def pairs(items):
  d={}
  for k,v in items:need(k not in d,'duplicate JSON key');d[k]=v
  return d
 def reject(value):raise ValueError('nonfinite JSON number')
 def finite(value):
  x=float(value);need(math.isfinite(x),'finite JSON number');return x
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=reject,parse_float=finite)
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def descriptor(value):
 need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor')
 p,h=value['path'],value['sha256']
 need(type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical lexical path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'full SHA256')
 return p,h
def ref(path,digest):return {'path':str(path),'sha256':digest}
def identity(s):return {k:getattr(s,'st_'+k)for k in IDENTITY}
def project(p,h):descriptor(ref(p,h));return PROJECT.get((p,h),p)
class Metadata:
 def __init__(self):self.checked={}
 def read(self,value):
  original,h=descriptor(value);p=Path(project(original,h))
  need(p.is_relative_to(R)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'bounded source/metadata domain')
  need(p.suffix in ('.json','.py','.md','.txt','.diff','.v','.sh'),'bounded source/metadata suffix')
  b=p.lstat();need(stat.S_ISREG(b.st_mode)and b.st_nlink==1 and b.st_size<=MAX_METADATA and p.resolve()==p,'bounded canonical metadata leaf')
  raw=p.read_bytes();need(identity(b)==identity(p.lstat())and sha(raw)==h,'stable metadata identity/hash '+str(p))
  row={'sha256':h,'bytes':len(raw)};need(str(p)not in self.checked or self.checked[str(p)]==row,'stable repeated metadata read');self.checked[str(p)]=row
  return raw
 def doc(self,value):return strict(self.read(value))
def merge(declarations):
 pins={};projections=[]
 for label,items in declarations:
  need(type(items)is dict,'declared finite pin map')
  for p,h in items.items():
   q=project(p,h)
   if q!=p:projections.append({'declared_by':label,'from':p,'sha256':h,'to':q})
   need(q not in pins or pins[q]==h,'conflicting physical input '+q);pins[q]=h
 need(len(pins)<MAX_FILES,'reserve generated history within16384')
 return dict(sorted(pins.items())),projections
def census(pins):
 rows={};total=0
 for name,h in pins.items():
  descriptor(ref(name,h));p=Path(name)
  need(p.is_relative_to(R)or p.is_relative_to(Path('/workspace/.proof-native'))or p.is_relative_to(Path('/workspace/.proof-linux'))or name==PY_CANONICAL,'physical input domain')
  s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<=s.st_size<=MAX_LEAF,'physical canonical stat-only leaf')
  for parent in p.parents:need(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve()==parent,'canonical directory ancestor')
  rows[name]=identity(s);total+=s.st_size;need(total<=MAX_TOTAL,'unchanged2GiB aggregate byte ceiling')
 return rows,total
def descriptors_in(value):
 if type(value)is dict:
  if set(value)=={'path','sha256'}:yield value
  else:
   for item in value.values():yield from descriptors_in(item)
 elif type(value)is list:
  for item in value:yield from descriptors_in(item)
def root_review(value,pins,label):
 need(value.get('issuer')=='root'and value.get('source_review_passed')is True and value.get('blocking_findings')==[],'passed concrete root review '+label)
 need(value.get('proof_acceptance')is value.get('full_port_complete')is False,'root source review has no proof authority')
 checked=value.get('checked_files');need(type(checked)is dict and all(checked.get(p)==h for p,h in pins.items()),'review binds exact sources '+label)
def derive_history(m,base,old,prefix,vectors,peer):
 need(len(base)==17 and base['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and len(base['input_refs'])==7719,'exact predecessor binding')
 need(prefix['issuer']=='source_candidate'and prefix['all_jobs_since_disposition_listed']is False and prefix['proof_acceptance']is prefix['full_port_complete']is False,'prefix remains non-root/incomplete')
 need(peer['source_metadata_review_passed']is True and peer['blocking_findings']==[]and peer['history']==PREFIX and peer['vectors']==VECTORS,'exact independently reviewed prefix')
 jobs=prefix['jobs'];need(len(jobs)==11 and same(jobs[:7],base['post_disposition_jobs']),'all seven prior job fields unchanged')
 need([j['session_id']for j in jobs]==SESSIONS and jobs[3]['session_id']is None,'exact11job order with genuine null')
 need(vectors['history']==PREFIX and vectors['complete_for_future_admission']is False,'source vector support only')
 leaders=copy.deepcopy(old['leaders']);controls=set(base['all_known_control_pids'])
 for job in jobs[7:]:
  need(type(job['actual_command_count'])is int and len(job['receipt_refs'])==job['actual_command_count']and job['all_command_receipts_listed']is True,'all actual command receipts')
  for receipt_ref in job['receipt_refs']:
   receipt=m.doc(receipt_ref);leader=receipt['leader']
   leaders.append(leader)
  controls.update(job['control_pids'])
 need(same(leaders,vectors['leaders'])and len(leaders)==585,'exact retained585group vector')
 need(sorted(controls)==prefix['all_known_control_pids']==vectors['required_absent_pids']and len(controls)==59,'exact59control union')
 need(599 not in controls,'recorded persistent exec service excluded by existing reviewed boundary')
 return jobs,leaders,sorted(controls)
def utc_time(value):
 need(type(value)is str and value.endswith(('Z','+00:00')),'explicit UTC timestamp')
 parsed=datetime.datetime.fromisoformat(value.replace('Z','+00:00'))
 need(parsed.tzinfo is not None and parsed.utcoffset()==datetime.timedelta(0),'zero-offset UTC timestamp')
 return parsed
def review_chronology(reviews,stamp):
 times={key:utc_time(value['recorded_utc'])for key,value in reviews.items()};now=utc_time(stamp)
 for root_key,peer_key in (('v12_root_review','v12_peer_review'),('materializer_root_review','materializer_peer_review')):
  need(times[peer_key]<=times[root_key]<=now,'independent review precedes bound root clearance '+root_key)
 need(times['v12_root_review']<=times['materializer_root_review'],'materializer root follows exact V12 root clearance')
def save(name,value):
 raw=encode(value);need(len(raw)<=MAX_METADATA,'bounded generated metadata')
 with(D/name).open('xb')as f:f.write(raw)
 return ref(D/name,sha(raw))
def build(config,configuration_ref=None):
 need(type(config)is dict and set(config)=={'schema','map_sources','packet_metadata','source_plan','v12_root_review','v12_peer_review','materializer','materializer_root_review','materializer_peer_review','history_completeness_basis'},'closed concrete assembly configuration')
 need(config['schema']=='persistent_string_promotion_selection_v9_configuration_v1','configuration schema')
 need(config['history_completeness_basis']=='root must independently establish no later ordinary jobs before admission','draft does not impersonate new root authority')
 for key,path in FINAL_PATHS.items():need(descriptor(config[key])[0]==str(path),'exact final successor path '+key)
 need(descriptor(configuration_ref)[0]==str(D/'configuration.final.json'),'exact final configuration provenance path')
 m=Metadata();need(same(m.doc(configuration_ref),config),'exact supplied final configuration bytes');pending=m.doc(CONFIG_BASE)
 need(same(config['map_sources'],pending['map_sources']),'all18 exact preliminary map declarations preserved')
 packet={descriptor(r)[0]:r['sha256']for r in config['packet_metadata']}
 need(len(packet)==len(config['packet_metadata']),'unique concrete packet metadata descriptors')
 need(all(packet.get(r['path'])==r['sha256']for r in pending['packet_metadata']),'all502 completed control/source packet pins preserved')
 base=m.doc(BASE);old=m.doc(OLD_HISTORY);prefix=m.doc(PREFIX);vectors=m.doc(VECTORS);peer=m.doc(PREFIX_PEER);promotion=m.doc(PROMOTION)
 need(promotion['canonical_promotion_executed']is True and promotion['all_694_v7_current_source_pins_match']is True and promotion['canonical_source']==ref(POOL,CURRENT_POOL),'exact completed canonical promotion')
 need(promotion['proof_acceptance']is promotion['full_port_complete']is promotion['usable_as_origin']is False,'promotion is not proof credit')
 jobs,leaders,controls=derive_history(m,base,old,prefix,vectors,peer)
 declarations=[('predecessor binding',base['input_refs']),('canonical promotion checked files',promotion['checked_files']),('completed prefix independent review',peer['checked_files'])]
 explicit={r['path']:r['sha256']for r in (BASE,OLD_HISTORY,PREFIX,VECTORS,PREFIX_PEER,PROMOTION,CONFIG_BASE,configuration_ref)}
 map_refs=[]
 for item in config['map_sources']:
  need(type(item)is dict and set(item)=={'descriptor','field'},'exact finite map source')
  value=m.doc(item['descriptor']);need(type(item['field'])is str and type(value[item['field']])is dict,'declared source field map')
  declarations.append((item['descriptor']['path']+'#'+item['field'],value[item['field']]));explicit.update({item['descriptor']['path']:item['descriptor']['sha256']});map_refs.append({'descriptor':item['descriptor'],'field':item['field'],'count':len(value[item['field']])})
 plan=m.doc(config['source_plan']);need(plan['schema']=='persistent_string_promotion_recovery_source_plan_v12'and plan['source_modules']==694 and plan['expected_reuse']==577 and plan['expected_fresh']==117,'V12 source plan census')
 declarations.append(('V12 source declarations',plan['source_inputs']))
 source=m.read(config['materializer']);need(b'16384'in source,'reviewed successor finite count ceiling present')
 reviews={k:m.doc(config[k])for k in ('v12_root_review','v12_peer_review','materializer_root_review','materializer_peer_review')}
 root_review(reviews['v12_root_review'],{config['source_plan']['path']:config['source_plan']['sha256']},'V12')
 root_review(reviews['materializer_root_review'],{config['materializer']['path']:config['materializer']['sha256']},'MAT7')
 for root_key,peer_key in (('v12_root_review','v12_peer_review'),('materializer_root_review','materializer_peer_review')):
  need(reviews[root_key]['checked_files'].get(config[peer_key]['path'])==config[peer_key]['sha256'],'root review binds exact independent review '+root_key)
 for key,value in reviews.items():
  need(value.get('schema')==REVIEW_SCHEMAS[key]and value.get('source_review_passed')is True,'exact passed source review '+key)
  if key.endswith('_peer_review'):need(type(value.get('reviewer'))is str and value['reviewer']not in ('','root'),'independent source reviewer role')
  need(value.get('blocking_findings')==[]and value.get('proof_acceptance')is value.get('full_port_complete')is False,'review scope '+key)
  need(type(value.get('checked_files'))is dict,'finite review map '+key);declarations.append((config[key]['path'],value['checked_files']))
 for key in ('source_plan','materializer',*reviews):explicit.update({config[key]['path']:config[key]['sha256']})
 # Every history descriptor is explicitly retained. Reading receipt/collection
 # metadata does not read the native payload declarations contained within it.
 for value in descriptors_in(jobs):m.read(value);explicit.update({value['path']:value['sha256']})
 for value in config['packet_metadata']:m.read(value);explicit.update({value['path']:value['sha256']})
 explicit.update({str(Path(__file__).resolve()):sha(Path(__file__).read_bytes())})
 declarations.append(('explicit finite source and control metadata',explicit));pins,projections=merge(declarations)
 for label,items in declarations:
  need(all(pins.get(project(p,h))==h for p,h in items.items()),'no omitted declaration '+label)
 need(all(pins.get(project(p,h))==h for p,h in base['input_refs'].items()),'all7719predecessor pins conserved under exact historical projection')
 need(pins.get(POOL)==CURRENT_POOL and pins.get(LOOP)==CURRENT_LOOP,'current canonical repaired sources physically selected')
 for name in ('preparation-result.json','post-disposition-history.json','root-one-shot-gate.json'):need(str(E/'persistent-string-promotion-boundary-bindings-v7'/name)not in pins,'future generated output excluded')
 rows,total=census(pins);stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
 for value in (base,promotion,*reviews.values()):
  need(utc_time(value['recorded_utc'])<=utc_time(stamp),'new binding follows completed source clearance')
 review_chronology(reviews,stamp)
 successor=copy.deepcopy(base);successor.update(recorded_utc=stamp,input_refs=pins,post_disposition_jobs=copy.deepcopy(jobs),all_known_control_pids=controls)
 need(all(same(successor[k],base[k])for k in base if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids')),'only four declared binding fields changed')
 bref=save('boundary-bindings.draft.json',successor)
 companion={'schema':'persistent_string_promotion_v12_actual_history_metadata_selection_v1','binding':bref,'source_history_support':PREFIX,'source_vectors_support':VECTORS,'source_peer':PREFIX_PEER,'jobs':jobs,'leaders':leaders,'leader_count':len(leaders),'control_pids':controls,'control_count':len(controls),'post_disposition_sessions':sorted(j['session_id']for j in jobs if j['session_id']is not None),'null_session_retained':True,'prior_seven_job_fields_preserved':True,'prefix_source_candidate_and_incomplete_flags_unchanged':True,'root_history_issued':False,'complete_for_future_admission':False,'future_prepared_history_same_hash_as_support_claimed':False,'checked_metadata_files':{p:r['sha256']for p,r in m.checked.items()},**FALSE}
 href=save('history-selection.json',companion)
 sref=save('leaf-size-metadata-final.json',{'schema':'persistent_string_promotion_selection_v9_stat_only_census_v1','input_count':len(pins),'total_input_bytes_stat_only':total,'rows':rows,'payload_hashes_reverified':False,**FALSE})
 lref=save('metadata-read-ledger.json',{'schema':'persistent_string_promotion_selection_v9_metadata_read_ledger_v1','checked_metadata_files':m.checked,'metadata_leaf_limit_bytes':MAX_METADATA,**FALSE})
 closure=save('finite-closure.json',{'schema':'persistent_string_promotion_selection_v9_finite_closure_v1','configuration':configuration_ref,'binding':bref,'history_selection':href,'base_binding':BASE,'map_sources':map_refs,'source_plan':config['source_plan'],'source_reviews':{k:config[k]for k in reviews},'packet_metadata':config['packet_metadata'],'historical_pair_projections':projections,'all7719predecessor_pins_conserved_after_exact_projection':True,'all_declared_maps_included_after_exact_projection':True,'input_count':len(pins),'total_input_bytes_stat_only':total,'metadata_count_cap':MAX_FILES,'leaf_byte_cap':MAX_LEAF,'total_byte_cap':MAX_TOTAL,'metadata_leaf_byte_cap':MAX_METADATA,'ordinary_history_jobs':11,'declared_worker_groups':585,'declared_control_pids':59,'stat_census':sref,'metadata_read_ledger':lref,'physical_payload_validator_unchanged':True,'root_must_establish_current_history_completeness':True,'prepared_history_will_use_binding_timestamp':True,**FALSE})
 return {'binding':bref,'history_selection':href,'closure':closure,'input_count':len(pins),'total_input_bytes_stat_only':total,'metadata_reads':len(m.checked),'jobs':11,'leaders':585,'controls':59,**FALSE}
def main():
 need(len(sys.argv)==3 and sys.argv[1]=='--config','exact configuration argument')
 p=Path(sys.argv[2]);need(p.parent==D and p.name=='configuration.final.json','owned final configuration')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=MAX_METADATA and p.resolve()==p,'bounded concrete configuration')
 raw=p.read_bytes();need(identity(s)==identity(p.lstat()),'stable configuration metadata')
 print(json.dumps(build(strict(raw),ref(p,sha(raw))),sort_keys=True))
if __name__=='__main__':main()
