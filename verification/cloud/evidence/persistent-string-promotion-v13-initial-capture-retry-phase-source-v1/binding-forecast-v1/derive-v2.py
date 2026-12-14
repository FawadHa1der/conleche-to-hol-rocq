"""Conditional H/Q size delta from immutable binding metadata and pinned AST."""
import ast,datetime,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent;OLD=E/'persistent-string-promotion-boundary-selection-v10-draft';NEW=E/'persistent-string-promotion-boundary-selection-v11-draft';P=E/'persistent-string-promotion-v13-history-preparation-size-source-v1'
inputs={
 'old_binding':(OLD/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f'),
 'new_binding':(NEW/'boundary-bindings.draft.json','77419c40ae666bcf0864a5d138fe36d1bae08aa4ea6b9ba9f1bb8b0e89796011'),
 'old_companion':(OLD/'history-selection.json','43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc'),
 'new_companion':(NEW/'history-selection.json','856f935f25a1df8543a539df8fb6598a661847c9a7f25d5e9b51be06ba18caa7'),
 'census':(NEW/'source-resolution-observation-v1/stat-census.json','125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'),
 'old_history_projection':(P/'history-projection.json','0f5c4e0c89ce6a7bcbc2396ee2893ac7a90d8a75d7ffe88abe1e7b94573b9611'),
 'old_final_review':(P/'final-review.json','b321c48077c5b8e64149e2be1d7efb26161c75831123648c02568a0cfd50d20f'),
 'old_shape_review':(P/'summary-shape-review-v1/review.json','8b53dbb123f08ad22453cec4673234ddeae3b12a89d1c9be20329e25963f8664'),
 'mat':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'summary':(E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py','016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277'),
 'helper':(E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py','e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'),
 'superseded_forecast_v1':(O/'forecast-v1.json','d48adb0ff21f16181e9d8365faaa4f33c551dc833df477f72c2a24ba397b3a02'),
 'policy':(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'),
 'new_serializer':(E/'persistent-string-promotion-v13-advisory-identity-width-observation-v2/serializer-lengths.json','1de274b3965b6f62c4ce3b246931070af5632fc486242e70fbcb34a02a4fe58f'),
 'independent_H':(O.parent/'independent-v4/history-forecast-v1.json','828fad5d56c87e5c494ca08de121cdc9cca93a15c2c96c84141038c129442143')}
raws={};docs={};checked={};checks=[]
def need(v,label):assert v,label;checks.append(label)
for k,(p,h)in inputs.items():
 b=p.read_bytes();need(len(b)<=16*2**20 and hashlib.sha256(b).hexdigest()==h,'bounded exact input '+k);raws[k]=b;checked[str(p)]=h
 if p.suffix=='.json':docs[k]=json.loads(b)
def enc(x):return (json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
mat=ast.parse(raws['mat']);functions={n.name:n for n in mat.body if isinstance(n,ast.FunctionDef)}
enc_expected=ast.parse("def encode(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\\n').encode()").body[0]
need(ast.dump(functions['encode'],include_attributes=False)==ast.dump(enc_expected,include_attributes=False),'exact literal MAT JSON encoder source')
hist_ast=next(n.value for n in functions['prepare'].body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='history'for t in n.targets))
expected=ast.parse("{'schema':'persistent_string_promotion_post_disposition_history_v13','issuer':'root','recorded_utc':binding['recorded_utc'],'root_disposition':binding['auditor_bundle']['root_disposition'],'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'jobs':binding['post_disposition_jobs'],'all_known_control_pids':binding['all_known_control_pids'],**FALSE}",mode='eval').body
need(ast.dump(hist_ast,include_attributes=False)==ast.dump(expected,include_attributes=False),'exact literal history dependency AST')
def history(binding):return {'schema':'persistent_string_promotion_post_disposition_history_v13','issuer':'root','recorded_utc':binding['recorded_utc'],'root_disposition':binding['auditor_bundle']['root_disposition'],'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'jobs':binding['post_disposition_jobs'],'all_known_control_pids':binding['all_known_control_pids'],'proof_acceptance':False,'full_port_complete':False}
old,new=docs['old_binding'],docs['new_binding'];need(old.keys()==new.keys(),'unchanged binding schema fields');changed=sorted(k for k in old if old[k]!=new[k]);need(changed==['input_refs','recorded_utc'],'only selection and root timestamp changed')
need(all(new['input_refs'].get(p)==h for p,h in old['input_refs'].items()),'all previous selected pairs retained exactly')
ho,hn=history(old),history(new);need([k for k in ho if ho[k]!=hn[k]]==['recorded_utc'],'only history timestamp changed')
oldraw,newraw=enc(ho),enc(hn);H=len(newraw);Hsha=hashlib.sha256(newraw).hexdigest();need(H==len(oldraw)==142293,'same exact history JSON length')
need(docs['independent_H']['source_projection_review_passed']is True and docs['independent_H']['new_history_forecast']['bytes']==H and docs['independent_H']['new_history_forecast']['sha256']==Hsha,'independent literal H forecast agrees')
need(hashlib.sha256(oldraw).hexdigest()==docs['old_history_projection']['history_encoding_prediction']['sha256'],'old literal history agrees with preserved forecast')
Hpath=docs['old_history_projection']['history_encoding_prediction']['future_path'];need(Hpath==str(E/'persistent-string-promotion-boundary-bindings-v10/post-disposition-history.json'),'unchanged MAT history path')
need(Hpath not in new['input_refs']and Hpath not in old['input_refs'],'generated H path disjoint from both initial selections')
oldmap={**old['input_refs'],Hpath:hashlib.sha256(oldraw).hexdigest()};newmap={**new['input_refs'],Hpath:Hsha};N=len(newmap);SC=docs['census']['physical_bytes'];PH=SC+H
need(N==15722 and SC==1879160269 and PH==1879302562,'conditional new SC plus forecast H census')
for k in ['leaders','control_pids','post_disposition_sessions']:need(docs['old_companion'][k]==docs['new_companion'][k],'unchanged result vector '+k)
need(docs['new_companion']['binding']=={'path':str(inputs['new_binding'][0]),'sha256':inputs['new_binding'][1]},'new companion exact binding reference')
# Fixed summary witness uses only policy, its SHA and prepare-only schedule.
# Only three accounting scalar expressions contain count/total; no source function is executed.
st=ast.parse(raws['summary']);account=next(n for n in st.body if isinstance(n,ast.FunctionDef)and n.name=='_expected_accounting');ret=next(n.value for n in account.body if isinstance(n,ast.Return))
variable={k.value:ast.unparse(v)for k,v in zip(ret.keys,ret.values)if any(isinstance(n,ast.Name)and n.id in ['count','total']for n in ast.walk(v))}
need(variable=={'physical_file_count':'count','physical_bytes':'total','charged_bytes':'total + INDEX_BYTES'},'exact only three census-dependent summary scalars')
oldP=1879111469+len(oldraw);need([len(str(v))for v in [len(oldmap),oldP,oldP+16777216]]==[len(str(v))for v in [N,PH,PH+16777216]]==[5,10,10],'summary accounting scalar widths unchanged')
shape=docs['old_shape_review'];need(shape['source_shape_review_passed']is True and shape['blocking_findings']==[]and shape['all_non_census_fields_determined_by_fixed_policy_and_schedule']is True,'preserved independent closed summary shape review')
need(shape['summary_source']=={'path':str(inputs['summary'][0]),'sha256':inputs['summary'][1]}and shape['policy']=={'path':str(inputs['policy'][0]),'sha256':inputs['policy'][1]},'unchanged summary/policy source pins')
map_delta=len(enc({'complete_input_refs':newmap}))-len(enc({'complete_input_refs':oldmap}));history_delta=len(enc({'history':hn}))-len(enc({'history':ho}));href_delta=len(enc({'history_ref':{'path':Hpath,'sha256':Hsha}}))-len(enc({'history_ref':{'path':Hpath,'sha256':hashlib.sha256(oldraw).hexdigest()}}))
need(map_delta==1509 and history_delta==href_delta==0,'exact nested JSON length deltas')
helper_tree=ast.parse(raws['helper']);later=next(n for n in helper_tree.body if isinstance(n,ast.FunctionDef)and n.name=='later_history')
expected_guard=ast.parse("need(last<=utc(history['recorded_utc']),'history predates its records')").body[0]
expected_return=ast.parse("return leaders,sorted(pids),max(last,utc(history['recorded_utc'])),sorted(sessions-context['sessions'])").body[0]
need(ast.dump(later.body[-2],include_attributes=False)==ast.dump(expected_guard,include_attributes=False)and ast.dump(later.body[-1],include_attributes=False)==ast.dump(expected_return,include_attributes=False),'successful latest-history value equals the binding history timestamp')
oldlatest=datetime.datetime.fromisoformat(old['recorded_utc']).isoformat();newlatest=datetime.datetime.fromisoformat(new['recorded_utc']).isoformat()
latest_delta=len(enc({'latest_history_utc':newlatest}))-len(enc({'latest_history_utc':oldlatest}))
need(oldlatest!=newlatest and len(oldlatest)==len(newlatest)==32 and latest_delta==0,'changed latest-history timestamp preserves exact nested encoding width')
oldQ=docs['old_final_review']['conditional_preparation_result_bytes_lower'];need(oldQ==docs['old_final_review']['conditional_preparation_result_bytes_upper']==shape['complete_preparation_source_projected_bytes']==3243304,'preserved old successful-shape baseline')
Q=oldQ+map_delta+history_delta+href_delta+latest_delta;Benc=len(enc(new));need(Q==3244813 and Benc==len(raws['new_binding'])==3126408 and Q>=Benc,'new conditional Q and binding encoding relation')
provider=PH+16777216+50331648+132759064;remain=2147483648-provider;need(provider==2079170490 and remain==68313158,'conditional provider total with forecast H')
later=docs['new_serializer']['provider_margin_after_only_five_capture_metadata_files_for_observed_widths']-Benc-H-Q
report={'schema':'promotion_v13_retry_binding_H_Q_source_forecast_v2','checked_source_metadata':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'source_forecast_review_passed':True,'blocking_findings':[],'binding':{'path':str(inputs['new_binding'][0]),'sha256':inputs['new_binding'][1]},'new_binding_raw_bytes':len(raws['new_binding']),'new_canonical_binding_encoded_bytes':Benc,'changed_binding_fields':changed,'planned_history_encoding':{'future_path':Hpath,'bytes':H,'sha256':Hsha,'actual_artifact_issued':False},'conditional_prepared_count':N,'conditional_prepared_physical_bytes':PH,'conditional_provider_sum_bytes':provider,'conditional_provider_remaining_bytes':remain,'old_conditional_Q':oldQ,'nested_field_length_deltas':{'complete_input_refs':map_delta,'history':history_delta,'history_ref':href_delta,'latest_history_utc':latest_delta,'fixed_vectors_archive_authority_fields':0,'fixed_policy_summary_same_scalar_widths':0},'conditional_new_Q_bytes':Q,'Q_covers_binding_encoding':True,'summary_scalar_widths':[5,10,10],'latest_history_time_condition':'Successful later_history first requires last<=utc(history.recorded_utc), then returns their max; therefore latest_history_utc equals the NEW binding timestamp after isoformat normalization. Its value changes, while the exact nested encoding length remains equal. No current-time or successful-runtime observation is made.','latest_history_forecast_values':{'old':oldlatest,'new':newlatest,'nested_length_delta':latest_delta},'superseded_condition_wording_report':{'path':str(inputs['superseded_forecast_v1'][0]),'sha256':inputs['superseded_forecast_v1'][1]},'historical_source_shape_conditions':shape['conditions'],'current_source_shape_conditions':['Successful exact prepare-only integration contract with no extra summary/accounting exports.','All provider coverage and consumer predicates must actually complete; this source forecast does not establish them.','Current conditional prepared count15722 and physical bytes1879302562=1879160269+142293; fixed summary scalar digit widths are5/10/10.','Successful latest-history value equals the new binding timestamp; both old and new normalized timestamp widths are32 and their nested encoding delta is0.','All remaining U/K/R, bootstrap B, other controls, parsed heap/RSS and failure persistence remain pending.'],'old_shape_review':{'path':str(inputs['old_shape_review'][0]),'sha256':inputs['old_shape_review'][1]},'conditional_partial_later_remainder_before_all_other_U_K_R':later,'later_remainder_scope':'Subtracts only five width-projected metadata files, binding, forecast H and forecast Q. Every other required U/K/R/control term remains uncounted; no final fit claim.','bootstrap_B_bytes':None,'concrete_capture_and_issuer_sources_still_pending':True,'actual_H_Q_artifacts_observed_or_written':False,'consumer_or_summary_constructor_executed':False,'project_code_compiled_imported_or_evaluated':False,'new_payload_reads_or_stat_calls':False,'concrete_initial_stage_admission':False,'final_phase_budget_admitted':False,'proof_acceptance':False,'full_port_complete':False}
p=O/'forecast-v2.json';b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with p.open('xb')as f:f.write(b)
print(json.dumps({'report':{'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)},'checks':len(checks),'forecast_H':H,'forecast_H_sha256':Hsha,'conditional_Q':Q,'binding_encoded_bytes':Benc,'conditional_provider_total':provider,'B':None,'full_port_complete':False},sort_keys=True))
