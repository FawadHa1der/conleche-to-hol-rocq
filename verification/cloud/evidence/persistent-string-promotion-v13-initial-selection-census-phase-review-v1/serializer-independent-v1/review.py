"""Independent conditional serializer review. No real capture/reader/provider invocation."""
import ast,copy,hashlib,json,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
PINS={
'helper':(E/'persistent-string-promotion-v13-selection-phase-admission-source-v1/serializer-forecast-source-v1/serializer_lengths.py','04a91a9989338e9c23361f1fcd4aa5017f023fb6e385b14b7f91d84aeac5cbcc'),
'capture':(E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15'),
'writer':(E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77'),
'canonical':(E/'persistent-string-promotion-final-boundary-review-source-v5/canonical_capture.py','7453207d8d8939fd809dc0347963d9734e153dae2edabb8ecc4769aee51c51c4'),
'compact':(E/'persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py','fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962'),
'assessment':(D.parent/'review.json','73201007c7040865c95fdae01572f873d453625732dad3f4f84ea766ea6f582f'),
}
checked={};checks=[];raws={}
def need(v,label):
 assert v,label
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C),'bounded source/meta domain '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20,'bounded source/meta bytes '+p.name)
 need(hashlib.sha256(raw).hexdigest()==h,'exact source/meta SHA '+p.name)
 checked[str(p)]=h;return raw
for name,(p,h)in PINS.items():raws[name]=read(p,h)
trees={name:ast.parse(raw)for name,raw in raws.items()if name!='assessment'}
def definitions(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
defs={name:definitions(tree)for name,tree in trees.items()}
ns={'__name__':'_pure_serializer_independent_fixture'};exec(compile(raws['helper'],str(PINS['helper'][0]),'exec'),ns)
helper=ns['conditional_lengths']
need(not any(isinstance(n,ast.If)for n in trees['helper'].body),'no operational module entrypoint')
need(not any(isinstance(n,ast.Call)and ((isinstance(n.func,ast.Name)and n.func.id in ('open','exec','eval','compile'))or(isinstance(n.func,ast.Attribute)and n.func.attr in ('read','read_bytes','read_text','stat','lstat','open','prepare','materialize','create_owner','make_provider')))for n in ast.walk(trees['helper'])),'helper has no I/O, runtime or provider calls')
def pure_functions(label,names,extra=None):
 scope={'json':json,**(extra or {})};selected=[defs[label][name]for name in names]
 exec(compile(ast.Module(body=selected,type_ignores=[]),'<frozen pure encoder/identity functions>','exec'),scope);return scope
def assignment_value(function,name):
 return next(n.value for n in function.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def evaldict(node,values):
 need(isinstance(node,ast.Dict),'only frozen dictionary expression evaluated')
 return eval(compile(ast.Expression(node),'<frozen schema dictionary only>','eval'),dict(values))
def constant(label,name):
 node=next(n for n in trees[label].body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
 return ast.literal_eval(node.value)
keys=('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns');parents=('mode','dev','ino','nlink')
for label in ['capture','writer','canonical']:need(constant(label,'IDENTITY_KEYS')==keys,'exact leaf identity fields '+label)
need(constant('canonical','PARENT_KEYS')==parents,'exact canonical parent identity fields')
need(ns['IDENTITY_FIELDS']==keys and ns['PARENT_FIELDS']==parents,'forecast identity fields equal all original schemas')
capture_pure=pure_functions('capture',['encode','envelope','identity'],{'IDENTITY_KEYS':keys})
writer_pure=pure_functions('writer',['encode','envelope','identity'],{'IDENTITY_KEYS':keys})
canonical_pure=pure_functions('canonical',['identity','parent_identity'],{'IDENTITY_KEYS':keys,'PARENT_KEYS':parents})
compact=pure_functions('compact',['compact_metadata_bytes'])['compact_metadata_bytes']
for value in [{},[],{'quotes':'"','backslash':'\\','line':'\n','astral':'😀','unpaired':'\ud800'}, {'float':[1.2345,1e100,1e-200,-0.0],'bool':[True,False,None]}, {'nested':{'/x/é':[{'k':18446744073709551615}]}}]:
 need(ns['encoded_size'](value)==len(compact(value))==len(capture_pure['envelope'](value))==len(writer_pure['envelope'](value)),'compact/JSONL exact escaping/scalar length')
 need(ns['encoded_size'](value,True)==len(capture_pure['encode'](value))==len(writer_pure['encode'](value)),'pretty history/gate encoder length conserved')
for value in [float('nan'),float('inf'),float('-inf')]:
 try:ns['encoded_size']({'x':value})
 except ValueError:checks.append('nonfinite length encoding refuses')
 else:raise AssertionError('nonfinite encoding accepted')
# Derive success dictionary layouts from actual source expressions, without calling readers.
inventory_expr=next(n.value for n in defs['capture']['inspect_leaf'].body if isinstance(n,ast.Return))
writer_inventory_expr=next(n.value for n in defs['writer']['inspect_leaf'].body if isinstance(n,ast.Return))
read_expr=assignment_value(defs['capture']['read_leaf'],'report')
writer_read_expr=assignment_value(defs['writer']['read_leaf'],'report')
need(ast.dump(inventory_expr)==ast.dump(writer_inventory_expr),'capture and writer inventory dictionary expressions identical')
need(ast.dump(read_expr)==ast.dump(writer_read_expr),'capture and writer journal dictionary expressions identical')
cmethods={n.name:n for n in defs['canonical']['Capture'].body if isinstance(n,ast.FunctionDef)}
canonical_row_expr=assignment_value(cmethods['_read'],'row')
closure_expr=assignment_value(cmethods['finish'],'record')
physical_expr=next(n.value for n in ast.walk(cmethods['reread_all'])if isinstance(n,ast.Return)and isinstance(n.value,ast.Dict))
def reference(pins,sizes,wide):
 inventory={};journals=[];first={};second={};leafids={};allparents={}
 for path,sha in sorted(pins.items()):
  fields={key:18446744073709551615 for key in keys}if wide else {'mode':32768,'uid':0,'gid':0,'dev':0,'ino':0,'nlink':1,'size':sizes[path],'mtime_ns':0,'ctime_ns':0}
  pfields={key:18446744073709551615 for key in parents}if wide else {'mode':16384,'dev':0,'ino':0,'nlink':1}
  leaf=canonical_pure['identity'](types.SimpleNamespace(**{'st_'+k:v for k,v in fields.items()}))
  parent=canonical_pure['parent_identity'](types.SimpleNamespace(**{'st_'+k:v for k,v in pfields.items()}))
  ancestor={str(a):dict(parent)for a in reversed(PurePosixPath(path).parents)}
  leafids[path]=dict(leaf);allparents.update(copy.deepcopy(ancestor))
  inventory[path]=evaldict(inventory_expr,{'p':PurePosixPath(path),'d':sha,'identity':lambda ignored:dict(leaf),'s':None,'parents':copy.deepcopy(ancestor)})
  row=evaldict(read_expr,{'p':PurePosixPath(path),'expected':sha})
  row.update(bytes_observed=leaf['size'],observed_sha256=sha,completed=True,identity=dict(leaf),ancestors=copy.deepcopy(ancestor))
  journals.append(row)
  for target in [first,second]:
   crow=evaldict(canonical_row_expr,{'path':path,'self':types.SimpleNamespace(pins=pins)})
   crow.update(bytes_observed=leaf['size'],observed_sha256=sha,before_identity=dict(leaf),opened_identity=dict(leaf),after_fd_identity=dict(leaf),after_identity=dict(leaf),parents_before=copy.deepcopy(ancestor),parents_after=copy.deepcopy(ancestor),completed=True)
   target[path]=crow
 closure=evaldict(closure_expr,{'leaves':copy.deepcopy(leafids),'parents':copy.deepcopy(allparents)})
 closure.update(completed=True,leaf_count=len(pins),parent_count=len(allparents))
 physical=evaldict(physical_expr,{'self':types.SimpleNamespace(pins=pins,total=sum(sizes.values()),identities=leafids,parents=allparents,first_reads=first,second_reads=second),'closure':closure})
 # Every nested positive row remains in this function; only exact encoded lengths return.
 return {'compact_pinmap_bytes':len(compact(pins)),'compact_inventory_bytes':len(compact(inventory)),'each_compact_jsonl_bytes':sum(len(capture_pure['envelope'](row))for row in journals),'compact_boundary_capture_shape_for_same_path_set_bytes':len(compact(physical)),'distinct_parent_paths':len(allparents)}
def no_rows(value):
 if isinstance(value,dict):
  need(not(set(value)&{'identity','ancestors','before_identity','parents_before','first_reads','second_reads','leaf_identities','parent_identities','input_refs','inventory','rows'}),'no modeled positive rows returned')
  for v in value.values():no_rows(v)
 elif isinstance(value,list):
  for v in value:no_rows(v)
for paths in [['/fictional/a'],['/fictional/a','/fictional/b'],['/fictional/a/nested','/another/z'],['/fictional/quote"/line\n/é/😀','/x'],['/workspace/conleche-to-hol-rocq/verification/cloud/evidence/fictional/deep/leaf','/workspace/.proof-native/FICTIONAL.v']]:
 pins={p:hashlib.sha256(p.encode()).hexdigest()for p in paths};sizes={p:i*268435456 for i,p in enumerate(paths)}
 rows={p:{'declared_sha256':h,'size':sizes[p]}for p,h in pins.items()}
 before=(copy.deepcopy(pins),copy.deepcopy(rows));got=helper(pins,rows)
 for name,wide in [('minimum_valid_field_width_with_advisory_sizes',False),('conditional_20_digit_unsigned_field_width',True)]:
  want=reference(pins,sizes,wide);actual=got['forecasts'][name]
  for k,v in want.items():need(actual[k]==v,'source-derived complete nested schema '+name+' '+k)
  need(actual['inventory_two_journals_two_pinmaps_bytes']==want['compact_inventory_bytes']+2*want['each_compact_jsonl_bytes']+2*want['compact_pinmap_bytes'],'five-file sum conserves both repeated journals/maps')
  need(actual['within_existing128MiB_boundary_metadata_cap_for_this_modeled_path_set']is(want['compact_boundary_capture_shape_for_same_path_set_bytes']<=134217728),'unchanged128MiB conditional metadata bound')
  need(actual['identity_values_are_actual_observations']is actual['modeled_rows_or_success_reports_emitted']is False,'model grants no identity/report authority')
 need(pins==before[0]and rows==before[1],'input declarations/advisory sizes unmutated')
 need(all(got[k]is False for k in ['complete_actual_identity_rows_supplied','all_later_controls_counted','current_payload_contents_read','actual_capture_or_summary_called','phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete']),'conditional output false authority flags')
 no_rows(got)
# Refusal edge cases are tested independently of source authority.
validpins={'/fictional/a':'a'*64};validrows={'/fictional/a':{'declared_sha256':'a'*64,'size':0}}
for pins,rows in [(None,validrows),({},{}),(validpins,{}),({'relative':'a'*64},{'relative':{'declared_sha256':'a'*64,'size':0}}),({'/x/../a':'a'*64},{'/x/../a':{'declared_sha256':'a'*64,'size':0}}),({'/fictional/a':'A'*64},validrows),(validpins,{'/fictional/a':{'declared_sha256':'b'*64,'size':0}}),(validpins,{'/fictional/a':{'declared_sha256':'a'*64,'size':True}}),(validpins,{'/fictional/a':{'declared_sha256':'a'*64,'size':-1}}),(validpins,{'/fictional/a':{'declared_sha256':'a'*64,'size':1.0}})]:
 try:helper(pins,rows)
 except ValueError:checks.append('malformed fictional declaration/census rejected')
 else:raise AssertionError('malformed fictional declaration/census accepted')
# Re-evaluate existing authenticated SC metadata only. No filesystem payload observation.
assessment=json.loads(raws['assessment'])
def metadata(key):
 ref=assessment[key];return json.loads(read(ref['path'],ref['sha256']))
decl=metadata('selected_declaration');census=metadata('advisory_stat_census');provenance=metadata('root_source_observation')
need(provenance['outputs']['declaration.json']==assessment['selected_declaration']and provenance['outputs']['stat-census.json']==assessment['advisory_stat_census'],'same root source observation outputs')
need(decl['file_count']==census['file_count']==15714 and census['physical_bytes']==1879111469,'exact retained advisory initial SC census')
need(decl['input_refs'].keys()==census['rows'].keys()and sum(r['size']for r in census['rows'].values())==1879111469,'complete authenticated recorded size map')
actual_models=helper(decl['input_refs'],census['rows'])
for name,expected in [('minimum_valid_field_width_with_advisory_sizes',(49629200,70257834)),('conditional_20_digit_unsigned_field_width',(76728417,121894422))]:
 model=actual_models['forecasts'][name]
 need(model['file_count']==15714 and model['distinct_parent_paths']==1554,'complete SC model count/parents '+name)
 need(model['inventory_two_journals_two_pinmaps_bytes']==expected[0]and model['compact_boundary_capture_shape_for_same_path_set_bytes']==expected[1],'independent exact SC conditional encoding '+name)
 prior=assessment['conditional_serializer_lengths']['forecasts'][name]
 need(all(prior[k]==v for k,v in model.items()),'provisional assessment lengths match reviewed source '+name)
no_rows(actual_models)
record={'schema':'promotion_v13_conditional_serializer_independent_source_review_v1','source_author':'/root/phase_admission','reviewer':'/root/phase_admission/raw_lifetimes','source_review_passed':True,'blocking_findings':[],'source':{'path':str(PINS['helper'][0]),'sha256':PINS['helper'][1]},'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'source_schema_method':'Leaf/read/closure/physical dictionaries independently evaluated from frozen consumer AST expressions with wholly fictional fields. No consumer method or reader was invoked. Each modeled repeated ancestor/identity/read-map occurrence was encoded independently using frozen compact and JSONL encoder functions.','retained_advisory_assessment':{'path':str(PINS['assessment'][0]),'sha256':PINS['assessment'][1]},'reviewed_initial_SC_conditional_lengths':actual_models,'scope':'Exact source/schema/serializer checks and re-evaluation from authenticated retained declaration/advisory-stat records only. All positive modeled rows stay in memory; no selected payload contents or current stat observed.','conditions':['All identity fields in20-digit scenario must have at most20 unsigned decimal characters; negative or wider values are not covered by that conditional upper-width scenario.','Twenty-digit mode/size values need not be valid filesystem identities; they are encoding-width assumptions only.','UID/GID/nlink and ancestor identity records were not collected by the advisory census.','Caller must supply authenticated complete canonical declarations; helper is not the operational path/identity admission validator.','Only complete successful null-error rows modeled. Failure/error/traceback persistence remains separate.','Boundary same-path-set size is SC only; later U/K/R paths and values remain uncounted.','Full JSON objects, Unicode text and encoded output transient overlaps are outside these file-length figures; no heap/RSS bound.'],'pretty_history_preparation_gate_unchanged':True,'modeled_positive_rows_or_reports_emitted':False,'actual_capture_or_provider_called':False,'current_payload_contents_read_or_statted':False,'all_later_controls_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'review.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'review_sha256':hashlib.sha256((D/'review.json').read_bytes()).hexdigest(),'source_review_passed':True,'SC_conditional_five_file_bytes':[49629200,76728417],'SC_conditional_boundary_same_paths_bytes':[70257834,121894422],'final_phase_budget_admitted':False,'full_port_complete':False},sort_keys=True))
