from pathlib import Path
import ast,copy,hashlib,json,re,stat
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13';M=H/'migration';O=H/'migration-independent-draft02-v1';checks=[];checked={};raws={};docs={}
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def raw(p,h):
 p=Path(p);st=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(st.st_mode)and st.st_size<=16*2**20 and p.suffix in {'.py','.json','.txt','.md'}
 b=p.read_bytes();ck('finite source metadata pin '+str(p),hashlib.sha256(b).hexdigest()==h);checked[str(p)]=h;raws[str(p)]=b
 if p.suffix=='.json':docs[str(p)]=json.loads(b)
 return b
def require(x,m):
 if not x:raise ValueError(m)
def same(a,b):return json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False)
def refuse(label,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(label);return
 raise AssertionError('unexpected fixture acceptance '+label)
raw(M/'source-manifest.json','eaf97dc55375a3f9cd2c4f970dc5b8997c245852dc699fdb5765281cda921c8d');raw(M/'source-freeze.json','52bf7830f436eb9ed85f035e62fd5c8f6866890ca6af7926f8f840e3db9ccf4b');manifest=docs[str(M/'source-manifest.json')];freeze=docs[str(M/'source-freeze.json')]
ck('closed49 author source metadata entries',manifest['files_count']==len(manifest['files'])==49)
for p,h in manifest['files'].items():raw(p,h)
sourcep=M/'draft02/source_migration_v13.draft.py';s=raws[str(sourcep)].decode();t=ast.parse(s);held=raws[str(M/'draft01/source_migration_v13.draft.py')].decode()
def functions(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(text):return {n.targets[0].id:ast.dump(n,include_attributes=False)for n in ast.parse(text).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
ck('all32 definitions identical to held peer-reviewed source',functions(s)==functions(held)and len(functions(s))==32)
a,b=assignments(held),assignments(s);ck('only status and static assignment differ',set(a)==set(b)and {k for k in a if a[k]!=b[k]}=={'V13_STATUS','V13_STATIC_PROVENANCE'})
constants={n.targets[0].id:ast.literal_eval(n.value)for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and(n.targets[0].id.startswith('V13_')or n.targets[0].id=='V10_INCIDENT')}
hc={n.targets[0].id:ast.literal_eval(n.value)for n in ast.parse(held).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ['V13_STATUS','V13_STATIC_PROVENANCE']}
ck('exact three missing static anchors filled',constants['V13_STATUS']=='SOURCE_CANDIDATE'and {k for k in constants['V13_STATIC_PROVENANCE']if constants['V13_STATIC_PROVENANCE'][k]!=hc['V13_STATIC_PROVENANCE'][k]}=={'canonical_promotion','v7_root_preservation_disposition','v7_independent_preservation_review'}and all(v is not None for v in constants['V13_STATIC_PROVENANCE'].values()))
ck('freeze selects exact source and manifest',freeze['selected_source']==manifest['source']and freeze['selected_source']['sha256']=='b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed'and freeze['manifest']['sha256']==checked[str(M/'source-manifest.json')])
for d in constants['V13_STATIC_PROVENANCE'].values():ck('static actual metadata binding '+d['path'],checked.get(d['path'])==d['sha256'])
# Read one prior reviewer JSON as metadata, never its native or source input-map targets.
v8peer=constants['V13_V8_SOURCE_PEER'];raw(v8peer['path'],v8peer['sha256'])
names={'v10_ref','v10_doc','v10_rejected_fixture','_v13_preparation_provenance','v13_require_activation','v13_static_provenance','v13_preparation_provenance'}
selected=[n for n in t.body if isinstance(n,ast.FunctionDef)and n.name in names];ck('exact selected non-entrypoint functions',len(selected)==len(names))
ns={'ROOT':R,'CLOUD':C,'Path':Path,'re':re,'json':json,'hashlib':hashlib,'require':require,'same_json':same,**constants}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<independent-concrete-migration-static-fixture>','exec'),ns)
# Payload requests are predeclared fictional labels. No path here is dereferenced by the fixture.
allow={(constants['V13_PREP_SOURCE'],constants['V13_PREP_NEW']),(constants['V13_PREP_CANDIDATE'],constants['V13_PREP_NEW']),(constants['V13_PREP_BEFORE'],constants['V13_PREP_OLD']),(constants['V13_PREP_FAILED_SOURCE'],constants['V13_PREP_OLD']),(v8peer['path'],v8peer['sha256']),(constants['V13_ARCHIVE']['path'],constants['V13_ARCHIVE']['sha256'])}
incident=docs[constants['V10_INCIDENT']['path']]
allow.update((d['path'],d['sha256'])for d in incident['checked_source_and_failure_records'])
class ReaderBase:
 def __init__(self,override=None):self.cache=dict(docs);self.calls=[];self.override=override or {};self.cache.update(self.override)
 def json(self,path,digest=None):
  p=str(path);require(checked.get(p)==digest,'unlisted metadata descriptor');self.calls.append(('json',p,digest));return copy.deepcopy(self.cache[p])
 def payload(self,path,digest):
  p=str(path);require((p,digest)in allow,'unexpected fictional payload binding');self.calls.append(('fictional_payload_request',p,digest));return digest
class Snapshot(ReaderBase):
 def file(self,path,digest=None):return self.payload(path,digest)
class BoundOnly(ReaderBase):
 def bind(self,path,digest,retain=True,gate=False):require(retain is False and gate is False,'ordinary nonretained fixture bind only');return self.payload(path,digest)
history_ref={'path':str(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/history.json'),'sha256':'ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5'};history=docs[history_ref['path']]
ck('13job source prefix remains non-authoritative',history['issuer']=='source_candidate'and history['all_jobs_since_disposition_listed']is False and len(history['jobs'])==13)
ns['v13_require_activation']();checks.append('concrete literal static activation shape passes')
for cls in (Snapshot,BoundOnly):
 reader=cls();out=ns['v13_static_provenance'](reader);ck(cls.__name__+' all eight static JSON joins',set(out)==set(constants['V13_STATIC_PROVENANCE']))
 provenance=ns['v13_preparation_provenance'](reader,history);ck(cls.__name__+' exact archived Preparation membership',provenance=={'schema':'persistent_string_promotion_v13_preparation_historical_source_provenance_v1','manifest':constants['V13_STATIC_PROVENANCE']['v7_whole_generation_manifest'],'archive':{k:constants['V13_ARCHIVE'][k]for k in ('path','sha256')},'before_source':{'path':constants['V13_PREP_BEFORE'],'sha256':constants['V13_PREP_OLD']}})
 ck(cls.__name__+' current Preparation request remains new digest',('fictional_payload_request',constants['V13_PREP_SOURCE'],constants['V13_PREP_NEW'])in reader.calls)
 ck(cls.__name__+' canonical promotion remains uncompiled',out['canonical_promotion']['candidate_compiled']is False)
# Mutations are owned cached JSON copies under a fixed descriptor label: deliberately fictional negative vectors.
refs=constants['V13_STATIC_PROVENANCE'];promotion_path=refs['canonical_promotion']['path'];root_path=refs['v7_root_actual_review']['path'];record_path=refs['v7_root_preservation_disposition']['path'];peer_path=refs['v7_independent_preservation_review']['path'];manifest_path=refs['v7_whole_generation_manifest']['path']
def bad_static(label,path,mutate):
 value=copy.deepcopy(docs[path]);mutate(value);refuse(label,lambda:ns['v13_static_provenance'](Snapshot({path:value})))
bad_static('reject compiled-candidate promotion',promotion_path,lambda v:v.update(candidate_compiled=True))
bad_static('reject extra promotion authority field',promotion_path,lambda v:v.update(fresh_gate=True))
bad_static('reject boolean insertion offset',promotion_path,lambda v:v.update(insertion_byte_offset=True))
bad_static('reject wrong module-count census',promotion_path,lambda v:v.update(physically_checked_current_source_count=693))
bad_static('reject old Preparation in current-source census',promotion_path,lambda v:v['current_sources']['AguaLArenaNameStringPromotionPreparation'].update(sha256=constants['V13_PREP_OLD']))
bad_static('reject wrong physical source byte sum',promotion_path,lambda v:v.update(physically_checked_current_source_bytes=v['physically_checked_current_source_bytes']+1))
bad_static('reject prior V7 plan replay in promotion',promotion_path,lambda v:v['v8_plan'].update(sha256='0'*64))
bad_static('reject wrong preserving session',record_path,lambda v:v.update(preserved_by_sessions=[87575]))
bad_static('reject root-as-independent reviewer',peer_path,lambda v:v.update(reviewer='root'))
bad_static('reject absent peer archive binding',peer_path,lambda v:v['checked_files'].pop(constants['V13_ARCHIVE']['path']))
bad_static('reject generic terminal-normalization variant',root_path,lambda v:v.update(terminal_validation_variant='shlex normalization'))
bad_static('reject unavailable poll timestamp scope',root_path,lambda v:v.update(per_poll_local_recorded_utc_available=False))
bad_static('reject predecessor archive manifest schema',manifest_path,lambda v:v.update(schema='persistent_string_promotion_failed_generation_preservation_v6'))
bad_static('reject failed generation as reusable origin',manifest_path,lambda v:v.update(usable_as_origin=True))
wrong_history=copy.deepcopy(history);job=next(j for j in wrong_history['jobs']if j.get('session_id')==48634);job['actual_command_count']=117
refuse('reject incomplete failed48634 receipt history',lambda:ns['v13_preparation_provenance'](Snapshot(),wrong_history))
wrong_history=copy.deepcopy(history);job=next(j for j in wrong_history['jobs']if j.get('session_id')==48634);job['session_id']=70628
refuse('reject prior failed-session replay',lambda:ns['v13_preparation_provenance'](Snapshot(),wrong_history))
manifest_doc=docs[manifest_path];parent=Path(manifest_path).parent;before_path=str(parent/'inventory-before.json');after_path=str(parent/'inventory-after.json');bad_inventory=copy.deepcopy(docs[before_path]);bad_inventory.pop('generation/AguaLArenaNameStringPromotionPreparation.v')
refuse('reject two matching inventories omitting failed Preparation member',lambda:ns['v13_preparation_provenance'](Snapshot({before_path:bad_inventory,after_path:bad_inventory}),history))
saved=ns['V13_STATIC_PROVENANCE'];ns['V13_STATIC_PROVENANCE']={**saved,'canonical_promotion':None};reader=Snapshot();refuse('reject missing promotion before reader access',lambda:ns['v13_static_provenance'](reader));ck('missing promotion makes zero reader calls',reader.calls==[]);ns['V13_STATIC_PROVENANCE']=saved
# No direct current source/archive/native receipt bytes were loaded: finite physical reads were source or JSON only.
ck('physical read boundary stays in repository source metadata',all(Path(p).is_relative_to(C)and Path(p).suffix in {'.py','.json','.txt','.md'}for p in checked))
result={'schema':'persistent_string_promotion_v13_concrete_migration_independent_review_v1','component_source_review_passed':True,'blocking_findings':[],'source':manifest['source'],'author_manifest':{'path':str(M/'source-manifest.json'),'sha256':checked[str(M/'source-manifest.json')]},'author_freeze':{'path':str(M/'source-freeze.json'),'sha256':checked[str(M/'source-freeze.json')]},'check_count':len(checks),'checks':checks,'checked_files':checked,'checked_file_count':len(checked),'all32_definitions_unchanged_from_reviewed_held_source':True,'only_status_and_three_completed_static_refs_changed':True,'actual_static_json_joins_checked':True,'actual_archive_inventory_membership_metadata_checked':True,'Snapshot_and_BoundOnly_checked':True,'fictional_payload_binding_requests_only':True,'actual_canonical_source_or_archive_bytes_read':False,'native_receipts_or_processes_read':False,'full_recipe_core_executed':False,'full_later_history_executed':False,'combined_guard_outer_helper_review_passed':False,'runtime_admission_verified':False,'source_scope':'Concrete migration component only. Exact selected static/provenance functions ran over authenticated retained JSON plus explicit fictional payload labels. Every payload file/bind callback is a label assertion and supplies no physical integrity or input-map completeness. Full inherited recipe and later_history integration remain unexecuted; final combined source review is separate.','execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'review.json'
with p.open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'passed':True,'checks':len(checks),'checked_files':len(checked),'review':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size},'full_port_complete':False},sort_keys=True))
