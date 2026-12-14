"""Review actual capture-builder source; never invoke build_packet or consumers."""
import ast,builtins,hashlib,io,json,os
from pathlib import Path,PurePosixPath
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v11-draft';OLD=E/'persistent-string-promotion-boundary-selection-v10-draft'
H=D/'capture-packet-independent-v1';G=E/'persistent-string-promotion-v13-next-selection-root-capture-builder-v1';P=E/'persistent-string-promotion-v13-next-selection-staged-independent-v1/binder-capture-peer-v1'
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
SOURCE={'path':str(D/'capture-packet-source-v1/build.draft02.py'),'sha256':'7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'}
GEN={'path':str(G/'source-generation.json'),'sha256':'418b07ae4092dcda45a1985cd731bcbe4a177643a6ca0d17d57730e7e135c176'}
OFF={'path':str(P/'manifest.json'),'sha256':'d6039b82401e69474d6aecc1706ef96fef3dccafb338707bb6366b5970e573f5'}
RECEIPT={'path':'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json','sha256':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
pins={};cache={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def ck(v,s):
 if not v:raise AssertionError(s)
 checks.append(s)
def read(ref):
 p,h=ref['path'],ref['sha256'];ck(p.startswith(str(C)+'/')or ref==RECEIPT,'finite source metadata domain '+p);b=Path(p).read_bytes();ck(sha(b)==h,'exact source metadata hash '+p);ck(p not in pins or pins[p]==h,'consistent source metadata hash '+p);pins[p]=h;cache[p]=b;return b
def deny(*a,**k):raise AssertionError('pure generator attempted external observation')
def assigns(tree):return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def constant(raw,name,old=False):
 env={'R':str(R),'ROOT':str(R),'C':str(C),'CLOUD':str(C),'E':str(E),'EVIDENCE':str(E),'D':str(OLD if old else D)}
 def walk(n):
  if isinstance(n,ast.Constant):return n.value
  if isinstance(n,ast.Name):return env[n.id]
  if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Add):return walk(n.left)+walk(n.right)
  if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Div):return PurePosixPath(walk(n.left))/walk(n.right)
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('Path','str')and len(n.args)==1 and not n.keywords:return PurePosixPath(walk(n.args[0]))if n.func.id=='Path'else str(walk(n.args[0]))
  if isinstance(n,ast.Dict):return {walk(k):walk(v)for k,v in zip(n.keys,n.values)}
  if isinstance(n,ast.List):return [walk(v)for v in n.elts]
  raise AssertionError('unsupported finite literal')
 return walk(assigns(ast.parse(raw))[name].value)
offline=json.loads(read(OFF));review=json.loads(read({'path':str(P/'review.json'),'sha256':'cc88a46272606e0583c3bf14078eee186aa598a46614771b60ff325d64fcdd3f'}))
ck(review['scoped_source_review_passed']is True and review['blocking_findings']==[] and set(review['scope_apis'])=={'build_binder','build_capture_builder'},'exact positive generic source scope')
generation=json.loads(read(GEN));ck(generation['actual_placement_completed']is True and generation['actual_prepare_or_capture_executed']is False and generation['capture_packet_generated']is False and generation['concrete_builder_source_clearance_issued']is False,'root placement is only capture-builder source')
ck(generation['actual_placed_source']==SOURCE,'exact root-placed builder identity')
root_ref=generation['scoped_root_transform_clearance'];ck(root_ref=={'path':str(C/'persistent-string-promotion-v13-retry-binder-capture-transform-root-source-review-v1.json'),'sha256':'79795b59eb9baba19ffdecced2ee4078ad6ff42a504a29f5bba609d99bd2ecae'},'exact scoped generic root')
root=json.loads(read(root_ref));ck(root['issuer']=='root'and root['scoped_source_review_passed']is True and root['blocking_findings']==[] and all(root[k]is False for k in F),'positive source-only scoped root')
ck(set(root['scope_apis'])=={'build_binder','build_capture_builder'}and root['excluded_apis']==['validate_resolved_declaration']and root['independent_scoped_review']=={'path':str(P/'review.json'),'sha256':'cc88a46272606e0583c3bf14078eee186aa598a46614771b60ff325d64fcdd3f'}and root['source']==review['selected_source'],'root binds exact scoped peer and source')
params=json.loads(read(generation['parameters']));ck(params==generation['conservation']['parameters'],'exact nested current stage parameters')
source=read(review['selected_source']);ns={'__name__':'concrete_capture_builder_review_pure_transform'};exec(compile(source,review['selected_source']['path'],'exec'),ns)
bp=params['binder_parameters'];dp=bp['driver_parameters']
expected={ns['FIXED'][k]['path']for k in ('plan','final_plan','configuration','declaration','template','proposal','freeze','planner','driver','binder','capture')}|{ns['TARGETS'][k]for k in ('proposal','template','planner','driver','binder')}|{dp[k]['path']for k in ('planner_root','planner_peer')}|{bp[k]['path']for k in ('driver_root','driver_peer')}|{params[k]['path']for k in ('binder_root','binder_peer')}
declared=generation['conservation']['checked_source_metadata'];ck(set(declared)==expected and len(expected)==22,'exact finite22 source transformation inputs')
metadata={p:read({'path':p,'sha256':h})for p,h in declared.items()}
with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny):held,conservation=ns['build_capture_builder'](params,metadata)
actual=read(SOURCE);ck(len(actual)==19237,'actual capture builder exact19237bytes');ck(held=={SOURCE['path']:actual},'actual source equals pure rederived held buffer');ck(conservation==generation['conservation'],'root and peer transformation conservation agree')
old=metadata[ns['FIXED']['capture']['path']];ot,nt=ast.parse(old),ast.parse(actual);oa,na=assigns(ot),assigns(nt);slots={'D','CAPTURE','ROOT_LAUNCH','ACCEPTANCE_CONTRACT','FIXED'}
expected_locations={'D':str(D),'CAPTURE':str(E/'persistent-string-promotion-boundary-preparation-source-v10'),'ROOT_LAUNCH':str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11'),'ACCEPTANCE_CONTRACT':str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')}
for name,value in expected_locations.items():ck(ast.literal_eval(na[name].value)==value,'exact retargeted location '+name)
fixed=constant(actual,'FIXED');oldfixed=constant(old,'FIXED',old=True)
expected_fixed=dict(oldfixed);expected_fixed.update(binder={'path':str(D/'binding-source-v1/build.draft03.py'),'sha256':'696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'},binder_peer={'path':str(D/'binding-independent-v1/review.json'),'sha256':'de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e'},path_proposal={'path':str(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json'),'sha256':'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'})
ck(fixed==expected_fixed and len(fixed)==15,'only binder/binder-peer/path-proposal change within15FIXED leaves')
def mask(raw,nodes):
 lines=raw.splitlines(keepends=True);ranges=[]
 for name in slots:
  n=nodes[name].value;a=sum(map(len,lines[:n.lineno-1]))+n.col_offset;b=sum(map(len,lines[:n.end_lineno-1]))+n.end_col_offset;ranges.append((a,b,('<'+name+'>').encode()))
 for a,b,v in sorted(ranges,reverse=True):raw=raw[:a]+v+raw[b:]
 return raw
ck(mask(old,oa)==mask(actual,na),'all source bytes outside five value slots conserved')
for nodes in (oa,na):
 for key in slots:nodes[key].value=ast.Constant(value='reviewed-'+key)
ck(ast.dump(ot,include_attributes=False)==ast.dump(nt,include_attributes=False),'all other module AST conserved')
for oldnode in (n for n in ot.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))):
 newnode=[n for n in nt.body if getattr(n,'name',None)==oldnode.name][0];ck(ast.get_source_segment(old.decode(),oldnode)==ast.get_source_segment(actual.decode(),newnode),'unchanged capture-builder function '+oldnode.name)
baselines=constant(actual,'BASELINES');ck(baselines==constant(old,'BASELINES',old=True)and len(baselines)==6,'six exact baseline source/control descriptors conserved')
acceptance=constant(actual,'ACCEPTANCE');ck(acceptance==constant(old,'ACCEPTANCE',old=True)==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'),'actual acceptancev8 unchanged')
for value in [*fixed.values(),*baselines.values()]:read(value)
binder_raw=cache[fixed['binder']['path']];binder_fixed=constant(binder_raw,'FIXED');ck(len(binder_fixed)==9 and binder_fixed['decoder_receipt']==RECEIPT,'nine exact binder FIXED source metadata inputs')
for value in binder_fixed.values():read(value)
known=json.loads(cache[fixed['known_parameters']['path']]);dependencies={k:v for k,v in known['dependencies'].items()if v is not None}
ck(set(dependencies)=={'materializer','materializer_root_review','materializer_peer_review','summary_root_review','summary_peer_review'},'five non-null fixed dependency descriptors only')
for value in dependencies.values():read(value)
direct={}
for group in (fixed,baselines,binder_fixed,dependencies):
 for value in group.values():
  ck(value['path']not in direct,'distinct direct immutable input '+value['path']);direct[value['path']]=value['sha256']
ck(len(direct)==35,'complete finite35 direct fixed source/control reads')
downstream_raw=cache[fixed['downstream']['path']]
joins={'driver_provenance_identity':constant(binder_raw,'DRIVER'),'summary_source_selection_membership':constant(downstream_raw,'SUMMARY_SOURCE'),'summary_policy_selection_membership':constant(downstream_raw,'POLICY')}
for value in joins.values():read(value)
ck(len({v['path']for v in joins.values()})==3 and all(v['path']not in direct for v in joins.values()),'three descriptor-only joins distinguished from direct reads')
paths=json.loads(cache[fixed['path_proposal']['path']])['paths'];capture=expected_locations['CAPTURE'];launch=expected_locations['ROOT_LAUNCH']
outputs={capture+'/'+n for n in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{expected_locations['ACCEPTANCE_CONTRACT']}
future_dirs={capture,launch,paths['capture']['ATTEMPT'],paths['capture']['DEST']};future_exact=outputs|{acceptance,paths['capture']['REQUEST'],paths['capture']['RUNNER_REVIEW']}
for p in direct|{v['path']:v['sha256']for v in joins.values()}:
 ck(p not in future_exact and not any(p==d or p.startswith(d+'/')for d in future_dirs),'fixed source/control closure excludes future placement or runtime outputs '+p)
ck(conservation['same_actual_acceptance_v8_and_destination_v10']is True and conservation['same_materializer_collector_summary_core_compact_and_generic_downstream']is True,'materializer/collector/summary/core/compact and acceptance remain unchanged')
result={'schema':'promotion_v13_concrete_retry_capture_builder_source_checks_v1','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'offline_checked_source_metadata':dict(sorted(pins.items())),'required_direct_input_pins':dict(sorted(direct.items())),'descriptor_only_joins':joins,'future_packet_output_paths':sorted(outputs),'dynamic_input_obligations':['source_observation','binding','selected_history','binding_builder_root_review'],'dynamic_observation_obligations':['provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review'],'actual_source':SOURCE,'root_generation':GEN,'offline_generator_audit':OFF,'capture_builder_or_consumer_invoked':False,'source_only':True,**F}
cb=enc(result)
with(H/'checks.json').open('xb')as f:f.write(cb)
peer={'schema':'promotion_v13_concrete_retry_capture_builder_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':SOURCE,'checked_files':{SOURCE['path']:SOURCE['sha256']},'checked_file_count':1,'required_direct_input_pins':dict(sorted(direct.items())),'required_direct_input_count':35,'descriptor_only_joins':joins,'offline_generator_audit':OFF,'offline_concrete_checks':{'path':str(H/'checks.json'),'sha256':sha(cb)},'actual_root_source_generation':GEN,'actual_placed_source_reauthenticated':True,'only_five_assignment_values_changed':True,'only_three_FIXED_entries_changed':True,'all_functions_and_other_source_bytes_conserved':True,'fixed_inputs_disjoint_from_future_outputs':True,'actual_acceptance_v8_retained':True,'dynamic_invocation_inputs_require_explicit_current_authentication_and_output_disjointness':True,'actual_capture_packet_or_binding_or_runtime_execution_performed':False,'source_only':True,'scope':'Concrete capture-packet BUILDER source only. Thirty-five direct immutable input pins and three descriptor-only joins are separate from the one-source clearance map. Four top-level and six observation input descriptors remain invocation-specific. Arbitrary review maps are not expanded; six future packet outputs were not generated or observed.',**F}
b=enc(peer)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':str(H/'review.json'),'sha256':sha(b),'bytes':len(b),'check_count':len(checks),'checked_file_count':1,'direct_input_count':len(direct),'descriptor_join_count':len(joins),'checks_sha256':sha(cb),'source_only':True,**F},sort_keys=True))
