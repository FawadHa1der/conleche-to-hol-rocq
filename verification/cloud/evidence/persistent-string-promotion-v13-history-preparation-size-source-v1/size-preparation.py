"""Conditional encoded-result length only. No provider, prepare or validation call."""
import ast,datetime,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};checks=[]
def need(v,label):
 if not v:raise ValueError(label)
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C)and not p.is_symlink(),'finite source metadata '+p.name)
 b=p.read_bytes();need(len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h,'exact bounded source metadata hash '+p.name);checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def assignments(tree):return {t.id:n.value for n in tree.body if isinstance(n,ast.Assign)for t in n.targets if isinstance(t,ast.Name)}
def assigned(fn,name):return next(n.value for n in fn.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
projection=doc(O/'history-projection.json','0f5c4e0c89ce6a7bcbc2396ee2893ac7a90d8a75d7ffe88abe1e7b94573b9611')
binding_raw=read(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f');binding=json.loads(binding_raw)
companion=doc(D/'history-selection.json','43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc')
vectors=doc(E/'persistent-string-promotion-generation7-completed-history-prefix-v1/vectors.json','4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525')
need(companion['leaders']==vectors['leaders']and companion['control_pids']==vectors['required_absent_pids'],'companion exact successful helper vector constraints')
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py';mat=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
tree=ast.parse(mat);functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)};constants=assignments(tree)
false=ast.literal_eval(constants['FALSE']);need(false=={'proof_acceptance':False,'full_port_complete':False},'exact MAT8 FALSE')
namespace={'json':json};exec(compile(ast.Module(body=[functions['encode']],type_ignores=[]),'<exact MAT8 encoder only>','exec'),namespace);encode=namespace['encode']
history_expr=assigned(functions['prepare'],'history');need(not any(isinstance(n,ast.Call)for n in ast.walk(history_expr)),'literal history construction only')
history=eval(compile(ast.Expression(history_expr),'<exact history dictionary only>','eval'),{'binding':binding,'FALSE':false})
history_raw=encode(history);H=len(history_raw);Hsha=hashlib.sha256(history_raw).hexdigest();Hpath=projection['history_encoding_prediction']['future_path']
need(H==projection['history_encoding_prediction']['bytes']==142293 and Hsha==projection['history_encoding_prediction']['sha256'],'exact history prediction independently reencoded')
complete={**binding['input_refs'],Hpath:Hsha};N=len(complete);P=1879111469+H
need(N==15715 and P==1879253762,'exact conditional prepared census')
summary_path=E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py';summary_raw=read(summary_path,'016d30d8b3769ffb3e23ef0d97faa4b4f91880ac1a1aa70bbd5a6944fae68277')
summary_tree=ast.parse(summary_raw);sf={n.name:n for n in summary_tree.body if isinstance(n,ast.FunctionDef)};sc=assignments(summary_tree)
policy_path=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json';policy_sha='de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43';policy=doc(policy_path,policy_sha)
pure_names=('_need','_canon','_sha','_coverage','_expected_witness','_expected_accounting')
scope={'json':json,'hashlib':hashlib}
for k in ('PHASE_MODES','INDEX_BYTES'):scope[k]=ast.literal_eval(sc[k])
need(scope['PHASE_MODES']['prepare-only']==('materializer.prepare',)and scope['INDEX_BYTES']==16777216,'closed prepare-only schedule and index charge')
exec(compile(ast.Module(body=[sf[n]for n in pure_names],type_ignores=[]),'<six literal/metadata summary constructors only>','exec'),scope)
# Modeled positive summary data stays in memory solely to measure its exact shape.
summary=scope['_expected_witness'](policy,policy_sha,'prepare-only');summary['accounting']=scope['_expected_accounting']('prepare-only',N,P)
need(summary['accounting']['physical_file_count']==N and summary['accounting']['physical_bytes']==P and summary['accounting']['charged_bytes']==P+16777216,'fixed summary census and charged-byte relation')
need(summary['accounting']['retained_metadata_export_count']==2 and summary['accounting']['retained_accounting_export_count']==1,'exact two/one completed prepare-only export counters')
need(len(summary['phases'])==1 and len(summary['phases']['materializer.prepare']['maps'])==7 and len(summary['phases']['materializer.prepare']['whole_maps'])==2,'one phase and exact seven/two logical witness shape')
standalone_summary=len(encode(summary))
value=binding['archive_representation'];archive_expr=next(n.value for n in functions['archive_bytes'].body if isinstance(n,ast.Return))
representation=eval(compile(ast.Expression(archive_expr),'<archive result dictionary only>','eval'),{'value':value,'whole':value['whole']})
ctx={'FALSE':false,'history':history,'history_ref':{'path':Hpath,'sha256':Hsha},'memory':types.SimpleNamespace(pins=complete),'leaders':companion['leaders'],'pids':companion['control_pids'],'last':datetime.datetime.fromisoformat(binding['recorded_utc']),'sessions':companion['post_disposition_sessions'],'representation':representation,'historical_representation':summary}
result_expr=assigned(functions['prepare'],'result');result=eval(compile(ast.Expression(result_expr),'<conditional result dictionary only>','eval'),ctx)
prepared_bytes=len(encode(result));null_result={**result,'historical_representation':None};null_size=len(encode(null_result))
need(null_size==projection['preparation_size_baseline_with_null_summary_not_valid_result']==3232866,'separate null-summary baseline agrees')
need(standalone_summary==10087 and prepared_bytes-null_size==10438 and prepared_bytes==3243304,'exact nested summary and complete result length')
# Numeric integer-width envelope: total and total+index each stay10 decimal digits
# throughout the provider-admissible initial range; all other shape fields fixed.
admissible_total_max=1947615720
need(len(str(P))==len(str(admissible_total_max))==len(str(P+16777216))==len(str(admissible_total_max+16777216))==10,'same decimal widths throughout remaining provider-admissible total interval')
upper_summary=scope['_expected_witness'](policy,policy_sha,'prepare-only');upper_summary['accounting']=scope['_expected_accounting']('prepare-only',N,admissible_total_max)
need(len(encode(upper_summary))==standalone_summary and len(encode({**result,'historical_representation':upper_summary}))==prepared_bytes,'summary accounting interval cannot enlarge exact encoded size')
base_all_null={k:None for k in result};base_null_size=len(encode(base_all_null))
contributions={k:prepared_bytes-len(encode({**result,k:None}))for k in result}
need(base_null_size+sum(contributions.values())==prepared_bytes,'complete exact nested-field size decomposition')
remaining=14075711-len(binding_raw)-H-prepared_bytes
need(remaining==7565215,'explicit remaining provider allowance before K/R/other U')
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_conditional_preparation_size_envelope_v1','source_author':'/root/phase_admission','check_count':len(checks),'checks':checks,'checked_source_and_metadata':dict(sorted(checked.items())),'history_projection':ref(O/'history-projection.json'),'binding':ref(D/'boundary-bindings.draft.json'),'companion':ref(D/'history-selection.json'),'materializer':ref(mat_path),'summary_contract':ref(summary_path),'fixed_policy':ref(policy_path),
 'conditional_history_bytes':H,'conditional_history_sha256':Hsha,'conditional_prepared_physical_count':N,'conditional_prepared_physical_bytes':P,
 'standalone_prepare_only_summary_pretty_bytes':standalone_summary,'nested_summary_increment_vs_null':prepared_bytes-null_size,
 'preparation_result_bytes_lower':prepared_bytes,'preparation_result_bytes_upper':prepared_bytes,
 'equal_bound_condition':'Exact current binding and companion, SC+H census, successful fixed MAT8 shape and exact closed prepare-only summary contract. This does not predict successful provider or preparation execution. Any actual shape/predicate failure produces no accepted preparation result.',
 'numeric_accounting_width_interval':{'physical_bytes_min':P,'physical_bytes_max':admissible_total_max,'physical_count':N,'physical_total_decimal_digits':10,'charged_total_decimal_digits':10},
 'all_null_field_skeleton_bytes':base_null_size,'each_exact_field_increment_over_null_at_its_actual_indent':contributions,
 'binding_bytes_separate':len(binding_raw),'history_bytes_separate_from_nested_preparation_history':H,
 'budget_after_previously_counted_five_capture_metadata_files':{'starting_remainder_before_new_terms':14075711,'subtract_binding':len(binding_raw),'subtract_generated_history_artifact':H,'subtract_complete_preparation_result':prepared_bytes,'remaining_before_K_R_and_all_other_required_U':remaining},
 'not_counted_yet':['capsule K','independent boundary report R','required source/review/request/acceptance/control outputs not already in SC or fivefiles','actual external raw bootstrap/history/result/canonicalization overlaps','Python metadata/namespace/reference heap and process RSS','failure persistence'],
 'extracted_summary_constructor_names':list(pure_names),'public_summary_validator_called':False,'provider_or_memory_or_prepare_or_consumer_called':False,'modeled_history_preparation_or_summary_artifacts_written':False,'actual_history_preparation_or_summary_observed':False,'runtime_U_or_physical_selection_modified':False,'complete_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'preparation-size-envelope.json',report)
print(json.dumps({'report':str(O/'preparation-size-envelope.json'),'sha256':hashlib.sha256((O/'preparation-size-envelope.json').read_bytes()).hexdigest(),'checks':len(checks),'history_bytes':H,'conditional_preparation_lower':prepared_bytes,'conditional_preparation_upper':prepared_bytes,'summary_standalone_bytes':standalone_summary,'remaining_before_other_U_K_R':remaining,'actual_operational_artifacts_written':False,'full_port_complete':False},sort_keys=True))
