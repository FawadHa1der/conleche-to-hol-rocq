"""Independent selected03 source review; real source metadata and fictional fixtures only."""
import ast,copy,hashlib,json,os,stat,tempfile,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';D=C/'evidence/persistent-string-promotion-boundary-selection-v10-draft'
A=D/'selection-resolution-source-v1';OUT=Path(__file__).parent
SOURCE_SHA='f6db91a2185e5458c7fb137eea9742e3fe833ca7e3727512899aa82e89d08e04'
checked={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C),'source metadata domain '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20,'bounded source metadata '+p.name)
 need(hashlib.sha256(raw).hexdigest()==h,'exact source metadata '+p.name)
 checked[str(p)]=h;return raw
def doc(p,h):return json.loads(read(p,h))
m=doc(A/'manifest-v3.json','54de733fd107843ff12435329ea78f436889eeb5fd787ce180071c53f7396a23')
f=doc(A/'freeze-v3.json','a8a56e3b34a13cc3e8bcae63afdf2b6589e8111b7a9f93013b9103e72f855f68')
need(len(m['files'])==54 and f['manifest']['sha256']==checked[str(A/'manifest-v3.json')],'54-file exact author source closure')
for p,h in m['files'].items():read(p,h)
raw=read(A/'resolve.draft03.py',SOURCE_SHA);text=raw.decode();tree=ast.parse(text)
need(m['selected_source']==f['selected_source']=={'path':str(A/'resolve.draft03.py'),'sha256':SOURCE_SHA},'exact selected03 join')
ns={'__name__':'_independent_fictional_resolver_source','__file__':str(A/'resolve.draft03.py')}
exec(compile(raw,str(A/'resolve.draft03.py'),'exec'),ns)
need(ns['MAX_LEAF']==33554432 and ns['MAX_METADATA']==134217728,'exact source metadata limits')
defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
census_source=ast.get_source_segment(text,defs['census'])
calls=[n for n in ast.walk(defs['census'])if isinstance(n,ast.Call)]
need(not any(isinstance(n.func,ast.Attribute)and n.func.attr in ('read','read_bytes','read_text','open','raw','doc','file','bind')for n in calls),'census has no payload reader call')
need("path.lstat()"in census_source and "parents(path)"in census_source,'census only observes directory/leaf stat')
need(not any(isinstance(n.func,ast.Name)and n.func.id in ('eval','open','compile','exec')for n in calls),'census has no code execution or opening')
need("source_and_config_provenance_do_not_select_themselves':True"in text,'acyclic output provenance declaration')
need("pins=declaration['input_refs']"in text and "observed=census(pins,config['limits'])"in text,'main uses exact unmodified planner map')
need("supplied={p:reader.buffers[p]for p in wanted}"in text,'planner receives only fixed supplying records')
def refuses(call,label,classes=(ValueError,)):
 try:call()
 except classes:checks.append(label);return
 raise AssertionError(label)
for bad in [b'{"a":1,"a":2}',b'{"n":NaN}',b'{"n":Infinity}',b'{"n":-Infinity}',b'{"n":1e999}',b'{"n":-1e999}']:
 refuses(lambda bad=bad:ns['strict'](bad),'strict JSON rejects '+bad.decode())
need(ns['strict'](b'{"n":1e100,"a":[true,false,null]}')=={'n':1e100,'a':[True,False,None]},'strict finite JSON positive')
for bad in [None,{}, {'path':'relative','sha256':'1'*64},{'path':'/a/../b','sha256':'1'*64},{'path':'/a//b','sha256':'1'*64},{'path':'/a','sha256':'A'*64},{'path':'/a','sha256':'1'*63},{'path':'/a','sha256':'1'*64,'extra':0}]:
 refuses(lambda bad=bad:ns['descriptor'](bad),'malformed descriptor refuses '+repr(bad))
class Reader:
 def __init__(self,fiction):self.buffers={};self.pins={};self.total=0;self.fiction=fiction
 def raw(self,ref):
  p,h=ns['descriptor'](ref,metadata=True)
  if p in self.buffers:
   need(self.pins[p]==h,'same cached independent source descriptor '+Path(p).name);return self.buffers[p]
  b=self.fiction[p]if p in self.fiction else read(p,h)
  need(type(b)is bytes and hashlib.sha256(b).hexdigest()==h,'independent reader authenticates immutable bytes '+Path(p).name)
  need(len(b)<=ns['MAX_LEAF']and self.total+len(b)<=ns['MAX_METADATA'],'independent reader finite metadata limit '+Path(p).name)
  self.buffers[p]=b;self.pins[p]=h;self.total+=len(b);return b
 def doc(self,ref):return ns['strict'](self.raw(ref))
template=doc(ns['TEMPLATE']['path'],ns['TEMPLATE']['sha256'])
pdesc=template['known_source_anchors']['root_paths_proposal'];proposal=doc(pdesc['path'],pdesc['sha256'])
role={'schema':'promotion_v13_role_pre_selection_static_contract_v1','issuer':'root','recorded_utc':'2000-01-01T00:00:00+00:00','root_planner_authorship_clarification':'FICTIONAL IN-MEMORY TEST CONTRACT; not a root-issued selection.',
      'paths':copy.deepcopy(proposal['paths']),'phase_equations':copy.deepcopy(template['phase_equations']),'limits':copy.deepcopy(template['limits']),
      'initial_selection_scope':['FICTIONAL: retain exact planner-selected initial leaves.'],'excluded_until_later':['FICTIONAL: concrete capture, history, binding, capsule, report and controls.'],'allocation_obligations':['FICTIONAL: physical/provider/heap remain separate.'],
      'later_required_controls':{k:'FICTIONAL, later separately authenticated and reviewed.'for k in ['boundary','capsule_U','capture_acceptance','capture_source','fresh_scan','post_and_guard','writer']},
      'source_references':{'downstream_transformer_root':copy.deepcopy(ns['FIXED']['downstream_component_root']),'path_proposal':copy.deepcopy(pdesc),'pending_selection_contract':copy.deepcopy(ns['TEMPLATE']),'core_metadata_transformer_root_for_later_stage':{'path':str(C/'FICTIONAL_CORE_REVIEW_NOT_CREATED.json'),'sha256':'0'*64},'phase_ledger_clarification':{'path':str(C/'FICTIONAL_PHASE_NOTE_NOT_CREATED.json'),'sha256':'1'*64}},
      'physical_identity_or_current_absence_observed':False,**ns['FALSE'],**{k:True for k in ns['TRUE_ROLE_FIELDS']}}
need(set(role)==ns['ROLE_FIELDS'],'fictional contract complete schema')
ns['validate_role'](role,template,proposal);checks.append('fictional closed contract accepted')
mutations=[('true-as-one',lambda d:d.update(source_only=1)),('false-as-zero',lambda d:d.update(proof_acceptance=0)),('future-claim',lambda d:d.update(runtime_admission=True)),('unknown-field',lambda d:d.update(invented=True)),('missing-field',lambda d:d.pop('allocation_obligations')),('bad-timezone',lambda d:d.update(recorded_utc='2000-01-01T00:00:00+01:00')),('naive-time',lambda d:d.update(recorded_utc='2000-01-01T00:00:00')),('empty-role-obligation',lambda d:d['later_required_controls'].update(writer=' ')),('extra-role',lambda d:d['later_required_controls'].update(extra='fiction')),('extra-narrative-ref',lambda d:d['source_references'].update(extra=ns['TEMPLATE'])),('path-change',lambda d:d['paths']['capture'].update(SELF='/workspace/conleche-to-hol-rocq/verification/cloud/fiction.py')),('limit-bool',lambda d:d['limits'].update(capture_history_reserved_slots=True)),('phase-change',lambda d:d['phase_equations'].update(writer='U')),('known-ref-change',lambda d:d['source_references']['downstream_transformer_root'].update(sha256='0'*64))]
for label,mutate in mutations:
 changed=copy.deepcopy(role);mutate(changed);refuses(lambda changed=changed:ns['validate_role'](changed,template,proposal),'role refuses '+label)
role_path=str(D/'FICTIONAL_INDEPENDENT_ROLE_NOT_CREATED.json');role_raw=json.dumps(role,sort_keys=True,separators=(',',':')).encode()
role_ref={'path':role_path,'sha256':hashlib.sha256(role_raw).hexdigest()}
reader=Reader({role_path:role_raw});config_raw,declaration=ns['resolve'](reader,role_ref)
config=json.loads(config_raw);wanted={**ns['FIXED'],'role_specific_pre_selection_static_contract':role_ref}
need(config['pending_pre_selection_descriptors']==wanted,'exact five fixed plus one fictional static slot')
need(all(config[k]==template[k]for k in template if k!='pending_pre_selection_descriptors'),'every fixed template field conserved')
need(all(value is None for value in template['pending_pre_selection_descriptors'].values()),'input pending template unmutated')
base=json.loads(reader.buffers[template['known_source_anchors']['base_projection']['path']])['physical_input_refs'];expected=dict(base)
def merge(add):
 for p,h in add.items():
  need(p not in expected or expected[p]==h,'independent conflict-free leaf merge') if p in expected and expected[p]!=h else None
  expected[p]=h
merge({v['path']:v['sha256']for v in template['known_source_anchors'].values()});merge({v['path']:v['sha256']for v in wanted.values()})
for row in template['explicit_source_map_closures']:merge(json.loads(reader.buffers[row['descriptor']['path']])['checked_files'])
for name in ['downstream_component_peer','downstream_component_root','selection_assembler_source_peer','selection_assembler_source_root']:merge(json.loads(reader.buffers[wanted[name]['path']])['checked_files'])
merge({ns['TEMPLATE']['path']:ns['TEMPLATE']['sha256']})
need(declaration['input_refs']==expected,'independently reconstructed exact shallow conflict-free map')
need(declaration['file_count']==len(expected)and len(expected)<16384,'one generated-history slot reserved')
need(str(A/'resolve.draft03.py')not in expected,'driver does not add itself')
need(role_path in expected and all(v['path']not in expected and v['path']not in reader.buffers for k,v in role['source_references'].items()if k in ('core_metadata_transformer_root_for_later_stage','phase_ledger_clarification')),'nested later narrative descriptors neither read nor selected')
need(all(declaration[k]is False for k in ['concrete_runtime_binding_emitted','complete_phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete','payload_stat_census_performed']),'fictional resolve creates no runtime/current-observation authority')
need(not Path(role_path).exists(),'fictional contract never placed on filesystem')
# Filesystem fixtures contain only tiny invented metadata. No selected payload is opened.
oldC,oldD=ns['C'],ns['D']
with tempfile.TemporaryDirectory(prefix='v13-resolver-peer-fictional-')as temp:
 t=Path(temp);ns['C']=t;ns['D']=t/'selection';ns['D'].mkdir()
 def fixture(name,raw):
  p=t/name;p.write_bytes(raw);return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest()}
 ref=fixture('metadata.json',b'{"fictional":true}\n');meta=ns['Metadata']();first=meta.raw(ref)
 need(first==b'{"fictional":true}\n'and meta.total==len(first),'bounded fixture metadata read and charged')
 need(meta.raw(ref)is first,'cached immutable fixture bytes reused')
 refuses(lambda:meta.raw({**ref,'sha256':'0'*64}),'conflicting cached descriptor refuses')
 bad=ns['Metadata']();refuses(lambda:bad.raw({**ref,'sha256':'0'*64}),'incorrect fixture source digest refuses')
 need(not bad.buffers and bad.total==0,'failed read grants no cached metadata authority')
 (t/'metadata-link.json').symlink_to(t/'metadata.json')
 refuses(lambda:ns['Metadata']().raw({'path':str(t/'metadata-link.json'),'sha256':ref['sha256']}),'observed leaf symlink refuses')
 (t/'linked').symlink_to(t,target_is_directory=True)
 refuses(lambda:ns['Metadata']().raw({'path':str(t/'linked'/'metadata.json'),'sha256':ref['sha256']}),'observed parent symlink refuses')
 over=t/'sparse-fictional-metadata'
 with over.open('wb')as file:file.truncate(33554433)
 refuses(lambda:ns['Metadata']().raw({'path':str(over),'sha256':'0'*64}),'32MiB plus one metadata size refuses before read')
 meta=ns['Metadata']();meta.total=134217728-len(first)+1
 refuses(lambda:meta.raw(ref),'aggregate retained metadata plus one refuses')
 fresh=ns['D']/'source-resolution-observation-peer-fixture'
 need(ns['output_path'](str(fresh),{})==fresh and not fresh.exists(),'fresh source-only output selection does not create directory')
 refuses(lambda:ns['output_path'](str(fresh),{str(fresh/'leaf.json'):'0'*64}),'output descendant selected-leaf overlap refuses')
 refuses(lambda:ns['output_path'](str(ns['D']/'ordinary-output'),{}),'unreviewed output name refuses')
 fresh.mkdir();refuses(lambda:ns['output_path'](str(fresh),{}),'existing output directory refuses')
 new=fresh/'fictional.json';ns['write_new'](new,b'fixture')
 need(new.read_bytes()==b'fixture','exclusive fictional artifact bytes written')
 refuses(lambda:ns['write_new'](new,b'replaced'),'exclusive publication refuses overwrite',(FileExistsError,))
 need(new.read_bytes()==b'fixture','failed publication preserves old fixture')
ns['C'],ns['D']=oldC,oldD
# Synthetic lstat objects; no actual selected path is accessed.
oldPath,oldParents=ns['Path'],ns['parents'];stats={};parent_calls=[]
def s(size,mode=stat.S_IFREG|0o644):return types.SimpleNamespace(st_dev=1,st_ino=2,st_mode=mode,st_size=size,st_mtime_ns=3,st_ctime_ns=4)
class FakePath:
 def __init__(self,p):self.p=p
 def lstat(self):return stats[self.p]
 def __str__(self):return self.p
ns['Path']=FakePath;ns['parents']=lambda p:parent_calls.append(str(p))
limits=template['limits']
try:
 stats.update({'/fictional/z':s(1),'/fictional/a':s(9)})
 pins={'/fictional/z':'0'*64,'/fictional/a':'1'*64};obs=ns['census'](pins,limits)
 need(obs['physical_bytes']==10 and obs['sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes']==18,'synthetic sorted prefix and simultaneous join upper envelope')
 need(obs['rows']['/fictional/a']['declared_sha256']=='1'*64 and obs['rows']['/fictional/a']['size']==9,'declared digest is labeled not rehashed')
 need(parent_calls==['/fictional/a','/fictional/z'],'synthetic directory and leaf visits sorted')
 need(all(obs[k]is False for k in ['exact_selected_payload_hashes_verified','selected_nonmetadata_payload_contents_read','whole_map_identity_or_current_absence_accepted','generated_history_and_later_controls_counted','final_phase_budget_admitted','python_heap_or_rss_bound_proved','execution_authorization','proof_acceptance','full_port_complete','runtime_admission']),'advisory census grants no authentication/admission authority')
 for size in [1947615720,1947615721,2147483648,2147483649]:
  stats={'/fictional/large':s(size)};obs=ns['census']({'/fictional/large':'0'*64},limits)
  need(obs['necessary_provider_bound_before_history_and_later_controls']is(size<=1947615720),'provider necessary bound +/-1 '+str(size))
  need(obs['observed_aggregate_within_limit']is(size<=2147483648),'physical aggregate boundary '+str(size))
  need(obs['necessary_provider_physical_margin_before_history_and_later_controls']==1947615720-size,'exact negative provider margin '+str(size))
 for count in [16383,16384]:
  stats={f'/fictional/{i:05d}':s(0)for i in range(count)};obs=ns['census']({p:'0'*64 for p in stats},limits)
  need(obs['count_with_generated_history_reservation_within_limit']is(count==16383),'capture history count boundary '+str(count))
 for bad in [s(True),s(-1),s(1,stat.S_IFDIR|0o755),s(1,stat.S_IFLNK|0o777)]:
  stats={'/fictional/bad':bad};refuses(lambda:ns['census']({'/fictional/bad':'0'*64},limits),'invalid synthetic leaf stat refuses '+repr(bad))
finally:ns['Path'],ns['parents']=oldPath,oldParents
record={'schema':'promotion_v13_selection_resolution_independent_source_review_v1','reviewer':'/root/phase_admission/raw_lifetimes','source_author':'/root/selection_resolution','source_review_passed':True,'blocking_findings':[],'source':{'path':str(A/'resolve.draft03.py'),'sha256':SOURCE_SHA},'author_manifest':{'path':str(A/'manifest-v3.json'),'sha256':checked[str(A/'manifest-v3.json')]},'author_freeze':{'path':str(A/'freeze-v3.json'),'sha256':checked[str(A/'freeze-v3.json')]},'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'fixture_scope':'Actual fixed source metadata only; fictional in-memory role contract; synthetic lstat objects and tiny/sparse invented temporary metadata files. No production role contract or selected nonmetadata payload was opened or statted; no production resolve/main/census or runtime provider was executed.','fictional_declared_leaf_count':len(expected),'fixed_metadata_size_caps_preserved':True,'exact_planner_map_conserved_without_driver_additions':True,'narrative_contract_references_not_expanded_or_authenticated_by_driver':True,'source_metadata_authority':'Exact fixed and caller-selected descriptor SHA256 over bounded bytes. Cached bytes are authenticated retained observations, not a new read or current identity guarantee.','stat_authority':'Advisory size snapshots only. Parent-directory checks reject observed symlinks but are not a race-free physical identity protocol; input payload digests remain declarations.','publication_scope':'Fresh named direct-child directory; four source-observation artifacts, no binding/history/time authority. Necessary-limit failure remains an advisory failed observation.','upper_envelope_scope':'Sorted prefix plus twice current fictional leaf size is a source-derived upper envelope, excludes external live buffers and Python overhead, and is not observed RSS.','actual_production_observation_performed':False,'actual_provider_or_payload_operation_performed':False,'complete_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(OUT/'review.json').open('x')as file:json.dump(record,file,sort_keys=True,indent=2);file.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'fictional_declared_leaf_count':len(expected),'review_sha256':hashlib.sha256((OUT/'review.json').read_bytes()).hexdigest(),'source_review_passed':True,'actual_production_observation_performed':False,'full_port_complete':False},sort_keys=True))
