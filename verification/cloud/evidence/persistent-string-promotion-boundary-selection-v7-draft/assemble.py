"""Finite V11/V6 boundary selection draft: metadata/source reads and leaf stat only.

No prepare, physical payload hashing, process scan, proof, archive or gate call.
Final binding emission requires every concrete successor source/review anchor.
"""
import ast,copy,datetime,hashlib,json,re,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
BASE=E/'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json'
BASE_SHA='6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad'
HISTORY=E/'persistent-string-promotion-post-history-root-v11/post-disposition-history.json'
HISTORY_SHA='4e6cd61db5f20523650cd5b5767f45b440bc6f483e7b397689e970b65678821f'
RECIPE=C/'persistent-string-promotion-launch-candidate-v6.json'
RECIPE_SHA='6cb5364ce529e1e9ecb998cbc873891d7785840c0b01355c05faa38cf6d21ca1'
PY_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
PY_CANONICAL=PY_ALIAS+'.12'
PY_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
CAPS={'files':8192,'leaf_bytes':256*2**20,'total_bytes':2*2**30,'metadata_read_bytes':16*2**20}
HISTORICAL={
 (str(R/'rocq/AguaLArenaPoolCopy0Loop.v'),'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'):str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),
 (str(R/'rocq/AguaLArenaPoolCopy0.v'),'31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'):str(E/'pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v')}
CURRENT={str(R/'rocq/AguaLArenaPoolCopy0Loop.v'):'9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6',str(R/'rocq/AguaLArenaPoolCopy0.v'):'51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'}
FIXED={
 str(HISTORY):HISTORY_SHA,str(RECIPE):RECIPE_SHA,
 str(C/'pool-copy0-body-canonical-source-promotion-v1.json'):'4dec58d18663ae9e7f4485ad97a2746c9f43208890b1a7e28147c0b953a88dcf',
 str(C/'persistent-string-promotion-generation5-failure-preservation-root-disposition-v1.json'):'91fe0ac244407fd4b30335547efe76a3a179f20ec7f95d27897452856f1c6e79',
 str(C/'persistent-string-promotion-generation5-preservation-independent-actual-review-v1.json'):'87799efdce0474a05c12cb8cfd93121afd0ae080ea6138ba9aa5a4668418754b',
 str(C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json'):'18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996',
 str(C/'persistent-string-promotion-generation5-preservation-root-source-review-v1.json'):'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5',
 str(C/'persistent-string-promotion-generation5-preservation-independent-source-review-v1.json'):'d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee',
 str(C/'persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json'):'e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014',
 str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'):'3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1',
 str(C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json'):'cfb1dc98f7420623448142b40095578802046702599060e8fef287b65beb5893',
 str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json'):'9c90240aef40ecad619ae98ee542b38cf7f131facdf5b0cc0c1497cb99c7b45f',
 str(C/'persistent-string-promotion-gate-materialization-root-actual-acceptance-v5.json'):'593ab9324f59695171a8810e83a6803b5ee88e5589bc701836cbc45244b9e58c',
 str(C/'persistent-string-promotion-launch-root-draft-review-v6.json'):'7b23e3a3fc3888d3ebdc23904f51f54e0d20197f35722079cd6f29645a492816',
 str(C/'persistent-string-promotion-launch-independent-source-review-v6.json'):'b87f216d6130846fe27e71401663e705fb2354a04d3f72030d9d172c6f69b10c'}
SUCCESSOR_PATHS={
 'plan':C/'persistent-string-promotion-launcher-candidate-v11.json',
 'guard':E/'run-persistent-string-promotion-guard-v11.py',
 'outer':E/'launch-persistent-string-promotion-actual-v11.py',
 'helper':E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py',
 'source_migration':E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py',
 'source_root':C/'persistent-string-promotion-recovery-root-source-review-v11.json',
 'source_peer':C/'persistent-string-promotion-recovery-independent-source-review-v11.json',
 'materializer':E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py',
 'materializer_root':C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json',
 'materializer_peer':C/'persistent-string-promotion-boundary-builder-independent-source-review-v6.json'}
MAP_KEYS={'checked_files','source_inputs','source_pins','exact_input_sha256','checked_inputs','input_refs','inputs','outputs','pins','files','metadata_and_source_files_independently_hashed','metadata_and_source_files','checked_metadata_files','finite_metadata_inputs'}
COPY_MAP_KEYS={'retained_attempt_files','retained_metadata_copies'}
OUTPUT=E/'persistent-string-promotion-boundary-bindings-v6'
def need(v,m):
 if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def encode(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def validsha(v):return type(v)is str and re.fullmatch('[0-9a-f]{64}',v)is not None
def identity(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
class Selection:
 def __init__(self):self.pins={};self.origins={};self.reads={};self.redirects=[];self.expanded=set();self.opaque_inventories=[];self.unresolved_relative=[];self.extended_descriptors=[];self.explicit_native_receipts=set();self.lexical_alias_declarations=[]
 def add(self,path,sha,why):
  path=str(path);need(validsha(sha),'SHA256 descriptor '+why)
  need(path.startswith('/')and str(Path(path))==path and '..'not in Path(path).parts and '.env'not in Path(path).parts,'canonical absolute non-env selected path '+path)
  if path==PY_ALIAS:
   need(sha==PY_SHA and self.pins.get(PY_CANONICAL)==PY_SHA,'only exact preexisting reviewed Python alias projection')
   self.lexical_alias_declarations.append({'path':path,'sha256':sha,'canonical':PY_CANONICAL,'why':why});path=PY_CANONICAL
  if (path,sha)in HISTORICAL:
   old=path;path=HISTORICAL[(path,sha)];self.redirects.append({'from':old,'to':path,'sha256':sha,'why':why})
  need(path not in self.pins or self.pins[path]==sha,'conflicting descriptor '+path+' from '+why)
  self.pins[path]=sha;self.origins.setdefault(path,[]).append(why)
  need(len(self.pins)<=CAPS['files'],'finite file cap exceeded '+str(len(self.pins)))
 def add_map(self,value,why):
  need(type(value)is dict,'declared map '+why)
  for p,h in value.items():
   if type(p)is str and p.startswith('/')and validsha(h):self.add(p,h,why)
   elif type(p)is str and p.startswith('/')and type(h)is dict and validsha(h.get('sha256')):self.add(p,h['sha256'],why+' explicit map record')
 def raw(self,path,sha,why):
  p=Path(path);need(p.is_relative_to(C)or(p.is_relative_to(Path('/workspace/.proof-native'))and p.suffix=='.json'),'finite selected JSON/source metadata domain')
  need(p.suffix in ('.json','.py','.md','.txt'),'only declared metadata/source reads')
  s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<=s.st_size<=CAPS['metadata_read_bytes'],'bounded canonical metadata leaf '+str(p))
  b=p.read_bytes();need(identity(s)==identity(p.lstat())and digest(b)==sha,'metadata hash/identity '+str(p))
  self.add(p,sha,why);self.reads[str(p)]={'sha256':sha,'bytes':len(b),'scope':'selected metadata/source only; declared payload maps not physically read'};return b
 def doc(self,path,sha,why):
  raw=self.raw(path,sha,why)
  try:return json.loads(raw)
  except json.JSONDecodeError as error:raise ValueError('selected metadata container is not JSON: '+str(path))from error
 def descriptors(self,value,why):
  if type(value)is list:
   for i,v in enumerate(value):self.descriptors(v,why+'['+str(i)+']')
  if type(value)is not dict:return
  for key in MAP_KEYS:
   if type(value.get(key))is dict:self.add_map(value[key],why+':'+key)
  for key in COPY_MAP_KEYS:
   for original,copy in value.get(key,{}).items() if type(value.get(key))is dict else []:
    if type(copy)is dict and validsha(copy.get('sha256'))and type(copy.get('path'))is str:
     if type(original)is str and original.startswith('/'):self.add(original,copy['sha256'],why+':'+key+' original')
     self.add(copy['path'],copy['sha256'],why+':'+key+' retained copy')
  path,sha=value.get('path'),value.get('sha256')
  if type(path)is str and validsha(sha)and set(value)not in ({'path','sha256'},{'path','sha256','bytes'},{'path','sha256','size'}):
   self.extended_descriptors.append({'path':path,'sha256':sha,'keys':sorted(value),'why':why})
  elif type(path)is str and validsha(sha):
   if path.startswith('/'):self.add(path,sha,why+' descriptor')
   elif path.startswith('verification/cloud/'):
    absolute=str(R/path)
    if self.pins.get(absolute)==sha:self.add(absolute,sha,why+' repeated relative descriptor')
    else:self.unresolved_relative.append((absolute,sha,why))
  # Hash maps have already been read as declarations, not recursively followed
  # as arbitrary container data. Other explicit descriptor objects are closed.
  for k,v in value.items():
   if k not in MAP_KEYS|COPY_MAP_KEYS:self.descriptors(v,why+':'+str(k))
 def expand_doc(self,path,value):
  # Archive member inventories describe payload membership. Reading their JSON
  # must never cause every archived native leaf to become a physical input.
  if type(value)is dict and value and all(type(v)is dict and 'kind'in v and 'path'in v for v in value.values()):
   self.opaque_inventories.append(path);return
  if type(value)is dict and value and all(type(k)is str and k.startswith('/')and validsha(v)for k,v in value.items()):
   self.add_map(value,path+':explicit flat pin map');return
  self.descriptors(value,path)
  if type(value)is not dict:return
  if path in self.explicit_native_receipts and type(value.get('evidence_files'))is dict and 'command'in value and 'inputs'in value:
   for name,sha in value['evidence_files'].items():
    need(type(name)is str and Path(name).name==name and validsha(sha),'closed receipt evidence name')
    self.add(Path(path).parent/name,sha,path+':raw receipt evidence')
  if type(value.get('archive'))is dict and 'inventory_before_sha256'in value:
   for name,key in [('inventory-before.json','inventory_before_sha256'),('inventory-after.json','inventory_after_sha256')]:self.add(Path(path).parent/name,value[key],path+':complete inventory metadata')
 def closure(self,baseline):
  opaque_names={'inventory-before.json','inventory-after.json','generation-census.json','leaf-size-metadata-final.json','input-inventory.json'}
  for p in self.pins:
   if Path(p).name in opaque_names:self.opaque_inventories.append(p)
  while True:
   todo=sorted(p for p in self.pins if p not in baseline and p not in self.expanded and p.endswith('.json')and not Path(p).name.endswith(('stdout.json','stderr.json'))and Path(p).name not in opaque_names and (Path(p).is_relative_to(C)or p in self.explicit_native_receipts))
   if not todo:break
   for p in todo:
    self.expanded.add(p);self.expand_doc(p,self.doc(p,self.pins[p],'finite new metadata closure'))
  unresolved=[]
  for p,h,why in self.unresolved_relative:
   if self.pins.get(p)!=h:unresolved.append((p,h,why))
  self.unresolved_relative=unresolved
 def census(self):
  rows={}
  for path in sorted(self.pins):
   p=Path(path);s=p.lstat();need(p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and 0<=s.st_size<=CAPS['leaf_bytes'],'finite leaf stat '+path)
   for parent in p.parents:need(stat.S_ISDIR(parent.lstat().st_mode)and parent.resolve()==parent,'canonical leaf ancestor')
   rows[path]={k:getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns')}
  total=sum(r['size']for r in rows.values());need(total<=CAPS['total_bytes'],'finite byte cap exceeded '+str(total));return rows,total
def preserve_baseline(selection,baseline):
 for p,h in baseline.items():need(selection.pins.get(HISTORICAL.get((p,h),p))==h,'baseline omission or nonhistorical mutation '+p)
 for p,h in CURRENT.items():need(selection.pins.get(p)==h,'current canonical source pin '+p)
 for (p,h),before in HISTORICAL.items():need(selection.pins.get(before)==h,'retained exact old source provenance')
 for name in ('post-disposition-history.json','root-one-shot-gate.json','preparation-result.json'):need(str(OUTPUT/name)not in selection.pins,'future prepared output must not be selected')

def clearance_review(name,review,anchors,recorded):
 need(type(review)is dict and review['source_review_passed']is True and review['proof_acceptance']is False and review['full_port_complete']is False,'final source clearance')
 need(review['blocking_findings']==[] and type(review['checked_files'])is dict,'closed clear source-review map')
 if name.endswith('_root'):
  need(review['issuer']=='root','root source-review issuer')
  peer=name.removesuffix('_root')+'_peer'
  need(review['independent_source_review']==anchors[peer],'root binds exact independent source review')
 else:
  need(type(review['reviewer'])is str and review['reviewer'].strip()and review['reviewer']!='root','independent source-review identity')
 required=('materializer',)if name.startswith('materializer')else('plan','guard','outer','helper','source_migration')
 for key in required:
  need(review['checked_files'].get(anchors[key]['path'])==anchors[key]['sha256'],'review omits exact source '+key)
 need(datetime.datetime.fromisoformat(review['recorded_utc'])<=datetime.datetime.fromisoformat(recorded),'binding after final source review')

def build(config,finalize=False):
 need(set(config)=={'schema','successor_anchors','additional_fixed_metadata'}and config['schema']=='persistent_string_promotion_v7_selection_source_configuration_v1','closed draft configuration')
 need(set(config['successor_anchors'])==set(SUCCESSOR_PATHS),'exact successor slots')
 s=Selection();old=s.doc(BASE,BASE_SHA,'immutable4406 baseline binding')
 need(len(old)==17 and len(old['input_refs'])==4406 and len(old['post_disposition_jobs'])==5,'exact baseline selection')
 for p,h in old['input_refs'].items():s.add(p,h,'immutable4406 baseline under only exact historical pair projection')
 for p,h in FIXED.items():s.add(p,h,'fixed actual/source metadata seed')
 for v in config['additional_fixed_metadata']:
  need(type(v)is dict and set(v)=={'path','sha256'},'explicit additional finite metadata descriptor');s.add(v['path'],v['sha256'],'explicit final source control')
 pending=[]
 for key,value in config['successor_anchors'].items():
  need(type(value)is dict and set(value)=={'path','sha256'}and value['path']==str(SUCCESSOR_PATHS[key]),'fixed successor path '+key)
  if value['sha256']is None:pending.append(key)
  else:s.add(value['path'],value['sha256'],'final successor '+key)
 need(not finalize or not pending,'cannot finalize with unresolved successor sources/reviews')
 history=s.doc(HISTORY,HISTORY_SHA,'root issued immutable seven-job support')
 need(len(history['jobs'])==7 and history['jobs'][:5]==old['post_disposition_jobs']and len(history['all_known_control_pids'])==42,'complete seven-job history preserves five old jobs')
 need([j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642],'exact ordinary job order including genuine null')
 need(history['root_disposition']==old['auditor_bundle']['root_disposition'],'same historical audit disposition')
 for job in history['jobs'][-2:]:
  for ref in job['receipt_refs']:s.explicit_native_receipts.add(ref['path']);s.add(ref['path'],ref['sha256'],'explicit new actual command receipt metadata')
 recipe=s.doc(RECIPE,RECIPE_SHA,'inert V6 replay recipe metadata')
 plan=s.doc(recipe['plan']['path'],recipe['plan']['sha256'],'current694 graph metadata');pins=s.doc(recipe['pins']['path'],recipe['pins']['sha256'],'current694 source digest declarations')
 need(len(plan['modules'])==len(plan['order'])==len(pins)==694 and sum(len(v['imports'])for v in plan['modules'].values())==6675,'unchanged complete694 graph')
 for name,row in plan['modules'].items():need(row['sha256']==pins[name],'current plan/pins source');s.add(R/row['path'],row['sha256'],'current physical694 source declaration')
 if config['successor_anchors']['materializer']['sha256']is not None:
  a=config['successor_anchors']['materializer'];tree=ast.parse(s.raw(a['path'],a['sha256'],'final materializer source constants only'))
  source_map=ast.literal_eval(next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets)))
  for name,(path,sha)in source_map.items():need(validsha(sha),'materializer cannot contain pending source '+name);s.add(path,sha,'final materializer SOURCES '+name)
  for name in ('plan','guard','outer','helper','source_root','source_peer','source_migration'):need(list(source_map[name])==[config['successor_anchors'][name]['path'],config['successor_anchors'][name]['sha256']],'materializer/exact successor source join '+name)
 s.closure(old['input_refs'])
 need(not s.unresolved_relative,'unclosed repeated relative descriptors '+str(s.unresolved_relative[:3]))
 preserve_baseline(s,old['input_refs'])
 unresolved_extended=[]
 for descriptor in s.extended_descriptors:
  path=descriptor['path'];sha=descriptor['sha256']
  if path.startswith(('rocq/','verification/cloud/')):path=str(R/path)
  if path==PY_ALIAS and sha==PY_SHA:path=PY_CANONICAL
  path=HISTORICAL.get((path,sha),path)
  if path.startswith('/')and s.pins.get(path)!=sha:unresolved_extended.append(descriptor)
 need(not finalize or not unresolved_extended,'unclosed extended input descriptors '+str(unresolved_extended[:3]))
 closed_pins=dict(s.pins)
 rows,total=s.census()
 result={'pending_successor_anchors':pending,'known_input_count':len(s.pins),'known_input_stat_bytes':total,'caps':CAPS,'baseline_selected_entries':4406,'baseline_exact_pair_projection_preserved':True,'current_694_physical_payloads_hashed':False,'metadata_read_count':len(s.reads),'opaque_archive_inventory_count':len(set(s.opaque_inventories)),'extended_descriptors_without_selected_leaf_count':len(unresolved_extended),'extended_descriptors_without_selected_leaf_first20':unresolved_extended[:20],'historical_lexical_alias_declaration_count':len(s.lexical_alias_declarations),'post_disposition_jobs':7,'historical_leaders':467,'historical_controls':42,'root_issued_history_support':{'path':str(HISTORY),'sha256':HISTORY_SHA},'future_prepared_history_hash_equals_issued_support_claimed':False,'final_binding_written':False,'actual_prepare_executed':False,'selected_payload_contents_read':False,'proof_acceptance':False,'full_port_complete':False}
 if finalize:
  now=datetime.datetime.now(datetime.timezone.utc).isoformat()
  for name in ('source_root','source_peer','materializer_root','materializer_peer'):
   a=config['successor_anchors'][name];review=s.doc(a['path'],a['sha256'],'final reviewed source clearance chronology');clearance_review(name,review,config['successor_anchors'],now)
  need(s.pins==closed_pins,'no selected leaf may be added after finite census')
  binding=copy.deepcopy(old);binding.update(recorded_utc=now,input_refs=dict(sorted(s.pins.items())),post_disposition_jobs=copy.deepcopy(history['jobs']),all_known_control_pids=history['all_known_control_pids'])
  need(all(binding[k]==old[k]for k in old if k not in ('recorded_utc','input_refs','post_disposition_jobs','all_known_control_pids')),'unchanged other17 binding fields')
  def save(name,v):
   p=H/name;b=encode(v);p.open('xb').write(b);return {'path':str(p),'sha256':digest(b),'bytes':len(b)}
  closure=save('finite-metadata-closure.json',{'pins':dict(sorted(s.pins.items())),'origins':s.origins,'historical_pair_redirects':s.redirects,'historical_lexical_alias_declarations':s.lexical_alias_declarations,'opaque_archive_inventories':s.opaque_inventories,'proof_acceptance':False,'full_port_complete':False})
  bref=save('boundary-bindings.draft.json',binding)
  save('leaf-size-metadata-final.json',{'binding':bref,'caps':CAPS,'leaves':rows,'total_stat_bytes':total,'explicit_closure_before_stat':closure,'current_payload_hashes_verified':False,'proof_acceptance':False,'full_port_complete':False})
  save('verified-metadata-reads.json',{'files':s.reads,'payloads_physically_read':False,'proof_acceptance':False,'full_port_complete':False})
  result.update(final_binding_written=True,binding=bref);save('selection-summary.json',result)
 return result,s
def main():
 need(sys.argv[1:]in (['--inspect-known'],['--finalize']),'explicit selection mode')
 config=json.loads((H/'source-anchors.pending.json').read_text());result,_=build(config,sys.argv[1]=='--finalize');print(json.dumps(result,indent=2,sort_keys=True))
if __name__=='__main__':main()
