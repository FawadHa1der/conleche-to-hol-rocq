"""Pure AST shape/length modeling; never calls provider, prepare or public validators."""
import ast,copy,datetime,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent
checked={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C),'finite source/metadata path '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20 and hashlib.sha256(raw).hexdigest()==h,'exact bounded source/metadata '+p.name)
 checked[str(p)]=h;return raw
summary_path=E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'
summary_raw=read(summary_path,'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277')
provider_path=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/provider.draft09.py'
provider_raw=read(provider_path,'b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3')
policy_path=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json'
policy_raw=read(policy_path,'de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43');policy=json.loads(policy_raw);policy_sha=hashlib.sha256(policy_raw).hexdigest()
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat_raw=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
projection_path=D.parent/'history-projection.json';projection=json.loads(read(projection_path,'0f5c4e0c89ce6a7bcbc2396ee2893ac7a90d8a75d7ffe88abe1e7b94573b9611'))
generation_path=E/'persistent-string-promotion-boundary-selection-v10-draft/binding-generation-v1/source-generation.json'
generation=json.loads(read(generation_path,'ca9da00718622cf2e3540e99060fc43cca1f9c3cd0b948640515e8b5bdebd67a'))
def output(key):
 ref=generation['outputs'][key];raw=read(ref['path'],ref['sha256']);need(len(raw)==ref['bytes'],'exact existing held '+key+' byte count');return json.loads(raw)
binding=output('binding');companion=output('history_selection')
need(projection['binding']=={k:generation['outputs']['binding'][k]for k in ['path','sha256']}and projection['companion']=={k:generation['outputs']['history_selection'][k]for k in ['path','sha256']},'parent projection uses exact root-generated held source records')
stree=ast.parse(summary_raw);ptree=ast.parse(provider_raw);mtree=ast.parse(mat_raw)
sdefs={n.name:n for n in stree.body if isinstance(n,ast.FunctionDef)}
mdefs={n.name:n for n in mtree.body if isinstance(n,ast.FunctionDef)}
classes={n.name:{m.name:m for m in n.body if isinstance(m,ast.FunctionDef)}for n in ptree.body if isinstance(n,ast.ClassDef)}
def literal(tree,name):
 n=next(n for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
 return ast.literal_eval(n.value)
names={'_need','_canon','_sha','_coverage','_expected_witness','_expected_accounting'}
selected=[sdefs[name]for name in sorted(names)]
need(len(selected)==6 and not(names&{'_validate','validate_summary','compare_preparation_summaries'}),'only six pure constructor/hash helpers selected, no validator or provider')
ns={'json':json,'hashlib':hashlib,'PHASE_MODES':literal(stree,'PHASE_MODES'),'INDEX_BYTES':literal(stree,'INDEX_BYTES')}
exec(compile(ast.Module(body=selected,type_ignores=[]),'<pure source-shape constructors only>','exec'),ns)
need(ns['PHASE_MODES']['prepare-only']==('materializer.prepare',)and ns['INDEX_BYTES']==16777216,'exact one-phase schedule and index charge')
enc_ns={'json':json};exec(compile(ast.Module(body=[mdefs['encode']],type_ignores=[]),'<exact MAT pretty encoder only>','exec'),enc_ns);encode=enc_ns['encode']
need(len(policy['G7']['map_contexts'])==7 and len(policy['whole_representations'])==2,'seven G7 scopes and both whole refs required')
def assignment(function,name):
 return next(n.value for n in ast.walk(function)if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def evaluate(expression,values):
 return eval(compile(ast.Expression(expression),'<selected source dictionary/arithmetic expression>','eval'),values)
# Provider methods are not compiled or called. Only their dictionary expressions are modeled.
digest_expr=assignment(classes['_DigestScope']['finish'],'result')
whole_expr=assignment(classes['_WholeMapScope']['finish'],'result')
account_expr=assignment(classes['_OperationBudget']['accounting'],'result')
summary_method=classes['_Provider']['summary']
export_expr=next(n.args[0]for n in ast.walk(summary_method)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='_export')
account_update=next(n for n in ast.walk(summary_method)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and isinstance(n.func.value,ast.Name)and n.func.value.id=='accounting'and n.func.attr=='update')
need(all(isinstance(n,ast.Dict)for n in [digest_expr,whole_expr,account_expr,export_expr]),'exact provider output dictionary expressions only')
expected=ns['_expected_witness'](policy,policy_sha,'prepare-only')
phase=expected['phases']['materializer.prepare'];owner=types.SimpleNamespace(_policy_sha256=policy_sha)
for tag,spec in policy['G7']['map_contexts'].items():
 represented={p:policy['G7']['selected_logical_obligations'][p]['sha256']for p in spec['selected_paths']}
 fake=types.SimpleNamespace(_owner=owner,_tag=tag,_spec=spec,_represented=represented)
 value=evaluate(digest_expr,{'self':fake,'_sha':ns['_sha'],'_canon':ns['_canon']})
 need(value==phase['maps'][tag],'provider G7 result shape equals fixed summary constructor '+tag)
for tag,spec in policy['whole_map_contexts'].items():
 if 'materializer.prepare'in spec['required_phases']:
  fake=types.SimpleNamespace(_owner=owner,_tag=tag,_spec=spec,_represented=spec['represented_refs'])
  value=evaluate(whole_expr,{'self':fake,'_sha':ns['_sha'],'_canon':ns['_canon']})
  need(value==phase['whole_maps'][tag],'provider whole-map result shape equals fixed summary constructor '+tag)
need(len(phase['whole_maps'])==2 and sum(v['represented_count']==0 for v in phase['maps'].values())==2,'prepare includes both whole-map scopes and two empty G7 coverage maps')
# Independently repeat the literal history projection, never Memory/add_history/prepare.
history_expr=assignment(mdefs['prepare'],'history')
modeled_history=evaluate(history_expr,{'binding':binding,'FALSE':{'proof_acceptance':False,'full_port_complete':False}})
history_raw=encode(modeled_history);H=len(history_raw)
need(H==projection['history_encoding_prediction']['bytes']==142293 and hashlib.sha256(history_raw).hexdigest()==projection['history_encoding_prediction']['sha256'],'exact source history numeric length/hash rederived')
history_ref={'path':projection['history_encoding_prediction']['future_path'],'sha256':hashlib.sha256(history_raw).hexdigest()}
need(history_ref['path']not in binding['input_refs'],'initial map reserves new H leaf')
complete={**binding['input_refs'],history_ref['path']:history_ref['sha256']}
N=len(complete);P=generation['physical_bytes_stat_only']+H
need(N==15715==projection['initial_physical_count_with_predicted_history']and P==1879253762==projection['initial_physical_bytes_with_predicted_history'],'exact conditional SC+H census')
minimum=generation['physical_bytes_stat_only'];maximum=2147483648-16777216-50331648-132759064
need(minimum==1879111469 and maximum==1947615720 and minimum<=P<=maximum,'numeric initial provider necessary range')
need(len(str(minimum))==len(str(maximum))==len(str(minimum+16777216))==len(str(maximum+16777216))==10 and len(str(N))==5,'all variable summary count/charge digit widths fixed on this interval')
metrics=[]
for total in [minimum,P,maximum]:
 model=ns['_expected_witness'](policy,policy_sha,'prepare-only')
 model['accounting']=ns['_expected_accounting']('prepare-only',N,total)
 # Model raw accounting before summary's explicit completion normalization.
 owner=types.SimpleNamespace(_pins=range(N),_physical_bytes=total,_index=16777216,_work=50331648,_derived_charge=0,_exports=[None],_accounting_exports=[],_poisoned=False,_operation='summary',_scope=None,_phase=None,_phases={'materializer.prepare':{'completed':True}},_policy_sha256=policy_sha,_verified_g7=object())
 account=evaluate(account_expr,{'self':owner})
 fake=types.SimpleNamespace(_owner=owner)
 account.update({k.arg:evaluate(k.value,{'self':fake})for k in account_update.keywords})
 need(account==model['accounting'],'provider accounting dictionary and summary-normalization match fixed 2/1 contract '+str(total))
 provider_model=evaluate(export_expr,{'self':fake,'ordered':copy.deepcopy(model['phases']),'accounting':account})
 need(provider_model==model,'provider exported summary dictionary equals constructor '+str(total))
 need(len(model)==9 and len(account)==17 and len(model['phases']['materializer.prepare'])==5,'closed 9/17/5 field counts')
 need(account['retained_metadata_export_count']==2 and account['retained_accounting_export_count']==1 and account['operation_work_reserved_bytes']==account['derived_whole_reserved_bytes']==0,'completed one-phase accounting counters and zero transient charges')
 raw=encode(model);compact=(json.dumps(model,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
 increments=[]
 for before in [{'a':0,'historical_representation':None,'z':1},{'historical_representation':None,'history':{'fictional':'é\n'}},{'a':[0],'b':False,'historical_representation':None}]:
  after={**before,'historical_representation':model};absent={k:v for k,v in before.items()if k!='historical_representation'}
  increments.append((len(encode(after))-len(encode(before)),len(encode(after))-len(encode(absent))))
 need(all(pair==(10438,10475)for pair in increments),'exact top-level null replacement/addition costs with different adjacent fields')
 need(len(raw)==10087 and raw.count(b'\n')==179 and len(compact)==8236,'constant exact summary encodings '+str(total))
 metrics.append({'conditional_physical_bytes':total,'standalone_pretty_with_newline_bytes':len(raw),'compact_with_newline_bytes':len(compact),'top_level_null_replacement_delta_bytes':10438,'top_level_new_member_delta_bytes':10475})
 if total==P:actual_census_shape=model
result_expr=assignment(mdefs['prepare'],'result')
model_env={'history':modeled_history,'history_ref':history_ref,'memory':types.SimpleNamespace(pins=complete),'leaders':companion['leaders'],'pids':companion['control_pids'],'last':datetime.datetime.fromisoformat(binding['recorded_utc']),'sessions':companion['post_disposition_sessions'],'representation':{**binding['archive_representation'],'archive_decoded':False,'proof_acceptance':False,'full_port_complete':False},'historical_representation':None,'FALSE':{'proof_acceptance':False,'full_port_complete':False}}
null_result=evaluate(result_expr,model_env)
need(len(encode(null_result))==projection['preparation_size_baseline_with_null_summary_not_valid_result']==3232866,'same successful-result source projection with intentionally invalid null summary')
model_env['historical_representation']=actual_census_shape;complete_model=evaluate(result_expr,model_env)
need(len(encode(complete_model))==3243304==3232866+10438,'complete conditional preparation-result encoding length')
remainder=projection['provider_remainder_after_five_metadata_binding_and_predicted_history_before_preparation_other_U_K_R']-3243304
need(remainder==7565215,'conditional necessary allowance after modeled preparation only')
record={'schema':'promotion_v13_prepare_only_summary_shape_length_source_review_v1','source_author':'/root/phase_admission/raw_lifetimes','source_shape_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'summary_source':{'path':str(summary_path),'sha256':checked[str(summary_path)]},'provider_source':{'path':str(provider_path),'sha256':checked[str(provider_path)]},'policy':{'path':str(policy_path),'sha256':policy_sha},'history_projection':{'path':str(projection_path),'sha256':checked[str(projection_path)]},'scope':'Only six pure summary-shape helpers plus MAT encode and isolated literal dictionary expressions were evaluated. No provider methods, owner constructors, public summary validation, prepare, materialize, archive/payload reader or operational caller was invoked. Models stay in memory; only numeric lengths, schema descriptions and conditions are recorded.','closed_shape':{'summary_fields':9,'accounting_fields':17,'phase_fields':5,'prepare_phase_count':1,'g7_map_witnesses':7,'empty_g7_witnesses':2,'whole_map_witnesses_in_prepare':2,'whole_refs':2,'metadata_export_counter':2,'accounting_export_counter':1},'all_non_census_fields_determined_by_fixed_policy_and_schedule':True,'variable_scalar_fields':['accounting.physical_file_count','accounting.physical_bytes','accounting.charged_bytes'],'conditional_census':{'initial_selected_count':15714,'history_adds_one_leaf':True,'with_history_count':N,'initial_stat_bytes':minimum,'history_source_predicted_bytes':H,'with_history_source_predicted_bytes':P,'provider_necessary_physical_max':maximum,'history_remaining_nominal_range_bytes':[0,maximum-minimum]},'metrics_at_range_endpoints_and_projected_H':metrics,'standalone_pretty_lower_and_upper_bytes':[10087,10087],'top_level_null_replacement_delta_lower_and_upper_bytes':[10438,10438],'top_level_member_addition_lower_and_upper_bytes':[10475,10475],'nested_indentation_explanation':'Standalone pretty representation has178 internal newlines; embedding one level deeper adds356 spaces. Its10086 JSON-text bytes become10442 embedded value bytes; replacing4-byte null therefore adds10438. New member in a nonempty top-level object adds10475 including key/separator punctuation.','complete_preparation_source_projected_bytes':3243304,'conditional_provider_allowance_after_only_prior_five_metadata_binding_H_and_preparation_before_other_U_K_R':remainder,'conditions':['Successful exact prepare-only integration contract with no extra summary/accounting exports.','Required provider coverage and all consumer predicates must actually complete; this modeling does not establish them.','Physical count15715 and P1879111469+H within provider necessary maximum; fixed decimal digit widths explain equal endpoints.','Latest successful history time projection follows the parent source derivation; no current time or absence observation made.','All later U/K/R additions, root requests/acceptances, other source/control bytes, external buffers, serialization heap/RSS and failure persistence remain pending.'],'actual_summary_received_or_validated':False,'provider_or_prepare_or_consumer_called':False,'modeled_history_preparation_summary_artifacts_written':False,'actual_payload_or_archive_contents_read_or_statted':False,'all_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'review.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'review_sha256':hashlib.sha256((D/'review.json').read_bytes()).hexdigest(),'summary_pretty_lower_upper_bytes':[10087,10087],'top_level_null_replacement_delta_bytes':10438,'conditional_complete_preparation_bytes':3243304,'conditional_remaining_before_other_U_K_R':remainder,'modeled_summary_saved':False,'final_phase_budget_admitted':False,'full_port_complete':False},sort_keys=True))
