"""Static explicit-reader closure for MAT archive admission metadata only."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};required={};reasons={};maps={};logical={};assertions=[]
def need(v,s):
 assert v,s
 assertions.append(s)
def add(ref,reason):
 p,h=ref['path'],ref['sha256'];need(type(p)is str and type(h)is str and len(h)==64,'closed reference '+reason)
 need(p not in required or required[p]==h,'nonconflicting required pin '+p);required[p]=h;reasons.setdefault(p,[]).append(reason)
def raw(ref):
 p=Path(ref['path']);need(p.is_relative_to(C)or(str(p)in EXTERNAL and ref['sha256']==EXTERNAL[str(p)]),'source or exact historical receipt only')
 b=p.read_bytes();need(len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==ref['sha256'],'bounded authenticated source metadata '+p.name)
 checked[str(p)]=ref['sha256'];return b
def doc(ref,reason):add(ref,reason);return json.loads(raw(ref))
def addmap(values,label):
 maps[label]={'count':len(values),'files':dict(sorted(values.items()))}
 for p,h in values.items():add({'path':p,'sha256':h},label)
def source_env(source):
 env={}
 def value(n):
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,ast.Name):return env[n.id]
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='Path'and len(n.args)==1:return Path(value(n.args[0]))
  if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Div):return value(n.left)/value(n.right)
  if isinstance(n,ast.Dict):return{value(k):value(v)for k,v in zip(n.keys,n.values)}
  if isinstance(n,(ast.List,ast.Tuple)):return type([]if isinstance(n,ast.List)else())(value(x)for x in n.elts)
  raise ValueError('not a literal path declaration')
 for n in ast.parse(source).body:
  if isinstance(n,ast.Assign):
   try:v=value(n.value)
   except (KeyError,ValueError,TypeError):continue
   for t in n.targets:
    if isinstance(t,ast.Name):env[t.id]=v
 return env
need(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated source-only closure scan')
BREF={'path':str(D/'boundary-bindings.draft.json'),'sha256':'7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'}
EXTERNAL={}
binding=json.loads(raw(BREF));SC=binding['input_refs'];need(len(SC)==15714,'failed initial map remains exact15714')
selected={k:next(j for j in binding['post_disposition_jobs']if j['session_id']==binding[k])for k in ['preservation_session','verification_session']}
for j in selected.values():
 for r in j['receipt_refs']:
  if not Path(r['path']).is_relative_to(C):EXTERNAL[r['path']]=r['sha256']
matref={'path':str(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'),'sha256':'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'}
mat=raw(matref).decode();tree=ast.parse(mat);S=next(ast.literal_eval(n.value)for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='SOURCES'for t in n.targets))
def sr(k):return {'path':S[k][0],'sha256':S[k][1]}
def source(k):add(sr(k),'MAT named source '+k);return raw(sr(k)).decode()
archive_source=source('archive_outer');portable_source=source('portable_outer');worker_source=source('portable_worker');source('portable_factory')
archive_env=source_env(archive_source);portable_env=source_env(portable_source);worker_env=source_env(worker_source)
need(all(k in portable_env for k in ['HISTORY','HISTORY_SHA','ARCHIVE_OBSERVATION','ARCHIVE_OBSERVATION_SHA']),'portable outer literal historical descriptors resolved without execution')
need(set(worker_env['FIXED_REFS'])==set('producer_manifest inventory_before inventory_after outer_outcome outer_transcript tool_collection root_observation root_activation'.split()),'worker exact eight binding refs')
need(len(worker_env['SOURCE_PINS'])==5,'worker exact five source pins')

# preserved_archive_job: actual admission map, selected receipt and two explicit
# inventories. The receipt input/output maps are compared, not recursively read.
archive_job=selected['preservation_session'];decoder_job=selected['verification_session']
for label,job in [('preserved_archive_job',archive_job),('portable_decoder_job',decoder_job)]:
 outcome=doc(job['outcome'],'MAT '+label+' direct outcome');doc(job['launch_start'],'MAT '+label+' direct launch_start')
 activation=doc(outcome['root_disposition'],'MAT '+label+' operational disposition')
 addmap(activation['checked_files'],'MAT '+label+' activation.checked_files (entire named map)')
 add(activation['independent_source_review'],'outer.validate_disposition h[file_bytes] peer')
 for receipt in job['receipt_refs']:doc(receipt,'MAT '+label+' selected receipt metadata')
 if label=='preserved_archive_job':archive_outcome=outcome;archive_activation=activation
 else:decoder_outcome=outcome;decoder_activation=activation
archive_recipe=doc(sr('archive_recipe'),'MAT preserved_archive_job fixed recipe metadata')
manifest=doc(binding['preservation_manifest'],'MAT preserved_archive_job archive manifest metadata')
for stem in ['before','after']:
 ref={'path':str(Path(binding['preservation_manifest']['path']).parent/('inventory-'+stem+'.json')),'sha256':manifest['inventory_'+stem+'_sha256']}
 add(ref,'MAT preserved_archive_job final explicit inventory '+stem)

# portable_source_reviews and repeated precommand_failure are explicit named
# maps, not generic recursive traversal of every descriptor.
portable_root=doc(sr('portable_source_root'),'MAT portable_source_reviews root');add(sr('portable_source_peer'),'MAT portable_source_reviews peer')
addmap(portable_root['checked_files'],'MAT portable_source_reviews root.checked_files (entire named map)')
whitelist=doc(sr('precommand_failure_controls'),'MAT precommand_failure literal whitelist')
add(whitelist['root_disposition'],'MAT precommand_failure root disposition');addmap(whitelist['checked_files'],'MAT precommand_failure whitelist.checked_files (entire named map)')
history_ref={'path':str(portable_env['HISTORY']),'sha256':portable_env['HISTORY_SHA']}
history=doc(history_ref,'MAT portable_decoder_job fixed historical history')
for k in ['prior_absence','archive_root_observation','archive_receipt','archive_outer_outcome','archive_tool_collection']:
 add(history[k],'portable outer.validate_history history_reference '+k)
need(history['archive_receipt']==archive_job['receipt_refs'][0]and history['archive_outer_outcome']==archive_job['outcome']and history['archive_tool_collection']==archive_job['collection'],'historical producer descriptors agree with selected job')

# Decoder recipe has a single precisely authorized represented whole. All
# other nineteen map pairs remain physical and are checked against failed SC.
recipe=doc(decoder_outcome['recipe'],'MAT portable_decoder_job recipe')
decoder_ref=recipe['binding'];decoder_binding=doc(decoder_ref,'MAT portable_decoder_job decoder binding')
policy_ref={'path':str(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'),'sha256':'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'}
policy=json.loads(raw(policy_ref));context=policy['whole_map_contexts']['mat.portable_decoder_job.recipe_inputs']
need(context['source_record']==decoder_outcome['recipe']and context['source_field']=='exact_input_sha256','exact named whole-map authority')
need(len(recipe['exact_input_sha256'])==context['logical_map_entry_count']==20,'exact decoder20 map cardinality')
need(hashlib.sha256(json.dumps(recipe['exact_input_sha256'],sort_keys=True,separators=(',',':'),allow_nan=False).encode()).hexdigest()==context['logical_map_canonical_sha256'],'exact authorized decoder map canonical digest')
represented=context['represented_refs'];need(len(represented)==1,'one represented successful whole')
physical_recipe={}
for p,h in recipe['exact_input_sha256'].items():
 if p in represented:
  need(represented[p]==h,'represented whole exact digest');logical[p]={'sha256':h,'reader':'MAT portable_decoder_job scope.file at509-512','scope':'mat.portable_decoder_job.recipe_inputs'}
 else:physical_recipe[p]=h
addmap(physical_recipe,'MAT portable_decoder_job recipe physical complement (19)')

# Re-derive validate_binding's returned pins from its literal source body:
# archive plus eight FIXED_REFS, producer receipt and five SOURCE_PINS. MAT's
# subsequent loop explicitly excludes ARCHIVE; no whole is added to physical.
fixed_refs=worker_env['FIXED_REFS'];worker_pins={str(worker_env['ARCHIVE']):decoder_binding['archive']['sha256']}
for k,path in fixed_refs.items():
 need(decoder_binding[k]['path']==str(path),'worker exact binding path '+k);worker_pins[str(path)]=decoder_binding[k]['sha256']
worker_pins[decoder_binding['producer_receipt']['path']]=decoder_binding['producer_receipt']['sha256']
for p,h in worker_env['SOURCE_PINS'].items():need(p not in worker_pins or worker_pins[p]==h,'worker source map collision');worker_pins[p]=h
whole_path=str(worker_env['ARCHIVE']);need(whole_path==binding['archive_representation']['whole']['path']and binding['archive_representation']['mode']=='parts','selected parts representation')
addmap({p:h for p,h in worker_pins.items()if p!=whole_path},'MAT portable_decoder_job worker.validate_binding physical complement')
for k in [*fixed_refs,'producer_receipt']:
 add(decoder_binding[k],'MAT portable_decoder_job values/outer_transcript explicit '+k)
for name in ['OUTER_TEMPLATE','BASE_INVENTORY','PLAN']:
 p=str(worker_env[name]);add({'path':p,'sha256':worker_env['SOURCE_PINS'][p]},'MAT portable decoder/report explicit worker '+name)
add(sr('portable_outer_template'),'MAT portable_collection fixed template')
add(decoder_job['collection'],'MAT portable_collection selected full collection')
transcript=decoder_outcome['runner_combined_output'];add(transcript,'MAT portable_runner_terminal transcript bytes (metadata control, not opened here)')
for k in ['verification_result','parts_manifest']:add(binding[k],'MAT portable_report_relation fixed output metadata '+k)
for part in binding['archive_representation']['parts']:add(part,'MAT archive_bytes selected physical part (not opened here)')
need(whole_path not in required and whole_path not in SC,'whole remains logical and absent physical selection')
missing={p:h for p,h in required.items()if p not in SC};conflicts={p:{'required':h,'selected':SC[p]}for p,h in required.items()if p in SC and SC[p]!=h}
need(not conflicts,'no conflicting physical metadata/source descriptor')
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_mat_archive_internals_static_closure_v1','reviewer':'/root/capture_phase_recovery/phase_peer','source_analysis_passed':True,'blocking_findings':[],'scope':'Only preserved_archive_job/portable_decoder_job and their explicitly called metadata helpers; not a claim that all MAT.prepare closure is complete. No provider or runtime consumer execution.','binding':BREF,'materializer':matref,'checked_source_metadata':dict(sorted(checked.items())),'required_physical_refs':dict(sorted(required.items())),'required_physical_count':len(required),'physical_call_citations':dict(sorted(reasons.items())),'explicit_named_maps':maps,'logical_provider_refs':logical,'missing_from_failed_SC':missing,'conflicts_with_failed_SC':conflicts,'selected_archive_mode':'parts','whole_archives_added_to_physical_map':False,'read_receipt_inputs_as_metadata_only':{'producer_recipe_input_count':len(archive_recipe['exact_input_sha256']),'reason':'preserved_archive_job scope.validate_receipt compares receipt.inputs with recipe.exact_input_sha256; no memory.map or physical per-input replay in this helper.'},'check_count':len(assertions),'checks':assertions,'selected_payload_contents_read':False,'selected_payload_stat_performed':False,'provider_or_prepare_or_consumer_called':False,'new_binding_or_source_selection_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'archive-internals-closure.json'
with p.open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()},'required_physical':len(required),'missing_from_failed_SC':len(missing),'conflicts':len(conflicts),'logical_whole_refs':len(logical),'metadata_files_read':len(checked),'checks':len(assertions),'full_port_complete':False},sort_keys=True))
