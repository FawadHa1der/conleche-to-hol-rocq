"""Literal-source history and preparation shape projection; never calls prepare."""
import ast,datetime,hashlib,json,types
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';O=Path(__file__).parent
checked={};checks=[]
def need(v,label):
 if not v:raise ValueError(label)
 checks.append(label)
def read(p,h):
 p=Path(p);need(p.is_relative_to(C)and not p.is_symlink(),'finite source/metadata '+p.name)
 b=p.read_bytes();need(len(b)<=32*2**20 and hashlib.sha256(b).hexdigest()==h,'exact bounded source hash '+p.name);checked[str(p)]=h;return b
def doc(p,h):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def assignment(fn,name):return next(n.value for n in fn.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def save(p,v):
 with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
generation=doc(D/'binding-generation-v1/source-generation.json','ca9da00718622cf2e3540e99060fc43cca1f9c3cd0b948640515e8b5bdebd67a')
binding_raw=read(D/'boundary-bindings.draft.json','7c89eb72c6d14d871fa3756b2d83594adf2ba1f0fa33ee58b042acfafe47721f');binding=json.loads(binding_raw)
companion=doc(D/'history-selection.json','43c0b071fc38fae02af18a60c8647ccf8656876e731bab831b46bc3a2e6dfbbc')
need(generation['outputs']['binding']=={'bytes':len(binding_raw),**ref(D/'boundary-bindings.draft.json')},'exact issued source binding descriptor and bytes')
need(companion['binding']==ref(D/'boundary-bindings.draft.json')and companion['actual_prepare_executed']is False,'source companion joins binding without preparation')
need(companion['jobs']==binding['post_disposition_jobs']and companion['control_pids']==binding['all_known_control_pids'],'exact job/control source data')
need(len(companion['jobs'])==13 and len(companion['leaders'])==704 and len(companion['control_pids'])==68 and len(companion['post_disposition_sessions'])==12,'complete frozen13/704/68 source shape')
need(len(binding['input_refs'])==15714 and all(r['proof_acceptance']is r['full_port_complete']is False for r in (binding,companion,generation)),'exact initial map and false proof flags')
mat_path=E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py';mat_raw=read(mat_path,'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71');tree=ast.parse(mat_raw)
definitions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
namespace={'json':json}
for name in ('ROOT','CLOUD','E','OUTPUT','HISTORY_PATH','FALSE'):
 value=next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
 need(not any(isinstance(n,ast.Call)for n in ast.walk(value)),'pure global literal/expression '+name)
 namespace[name]=eval(compile(ast.Expression(value),'<fixed MAT8 global expression>','eval'),namespace)
need(namespace['FALSE']=={'proof_acceptance':False,'full_port_complete':False},'exact MAT8 FALSE assignment')
exec(compile(ast.Module(body=[definitions['encode']],type_ignores=[]),'<exact MAT8 pure encoder only>','exec'),namespace)
encode=namespace['encode'];history_expr=assignment(definitions['prepare'],'history')
need(isinstance(history_expr,ast.Dict)and not any(isinstance(n,ast.Call)for n in ast.walk(history_expr)),'history literal dictionary contains no consumer/provider calls')
history=eval(compile(ast.Expression(history_expr),'<exact MAT8 history construction only>','eval'),{**namespace,'binding':binding})
history_raw=encode(history);H=len(history_raw);Hsha=hashlib.sha256(history_raw).hexdigest();Hpath=namespace['HISTORY_PATH']
need(Hpath not in binding['input_refs'],'generated history has its reserved new physical slot')
need(history['recorded_utc']==binding['recorded_utc']and history['jobs']==companion['jobs'],'source history timestamp and job relation')
history_ref={'path':Hpath,'sha256':Hsha};complete={**binding['input_refs'],Hpath:Hsha}
archive_expr=next(n.value for n in definitions['archive_bytes'].body if isinstance(n,ast.Return))
need(isinstance(archive_expr,ast.Dict)and not any(isinstance(n,ast.Call)for n in ast.walk(archive_expr)),'archive result literal only; no archive reader called')
value=binding['archive_representation'];representation=eval(compile(ast.Expression(archive_expr),'<MAT8 conditional archive-result dictionary only>','eval'),{'value':value,'whole':value['whole']})
helper_path=E/'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py';helper=read(helper_path,'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588').decode()
later=next(n for n in ast.parse(helper).body if isinstance(n,ast.FunctionDef)and n.name=='later_history')
need("need(last<=utc(history['recorded_utc']),'history predates its records')"in ast.get_source_segment(helper,later),'successful helper requires latest historical date at most history date')
need("return leaders,sorted(pids),max(last,utc(history['recorded_utc'])),sorted(sessions-context['sessions'])"in ast.get_source_segment(helper,later),'successful helper latest return equals binding date under its required predicate')
latest=datetime.datetime.fromisoformat(binding['recorded_utc']);need(latest.utcoffset()==datetime.timedelta(0),'binding source UTC')
result_expr=assignment(definitions['prepare'],'result')
# The actual summary is not synthesized here. None is only a size-baseline placeholder.
base_result=eval(compile(ast.Expression(result_expr),'<MAT8 result shape with null summary size placeholder>','eval'),{**namespace,'history':history,'history_ref':history_ref,'memory':types.SimpleNamespace(pins=complete),'leaders':companion['leaders'],'pids':companion['control_pids'],'last':latest,'sessions':companion['post_disposition_sessions'],'representation':representation,'historical_representation':None})
need(base_result['historical_representation']is None and len(base_result['complete_input_refs'])==15715,'non-operational null-summary size baseline with exact SC+H map')
base_size=len(encode(base_result))
field_sizes={name:len(encode(value))for name,value in base_result.items()if name!='historical_representation'}
need(set(base_result)==set('schema history history_ref complete_input_refs leaders required_absent_pids latest_history_utc post_disposition_sessions archive_representation historical_representation physical_identity_or_current_absence_observed gate_issued compiler_launch_authorized proof_acceptance full_port_complete'.split()),'exact preparation field shape')
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
report={'schema':'promotion_v13_literal_history_and_preparation_size_projection_v1','source_author':'/root/phase_admission','check_count':len(checks),'checks':checks,'checked_source_and_metadata':dict(sorted(checked.items())),'binding':ref(D/'boundary-bindings.draft.json'),'companion':ref(D/'history-selection.json'),'materializer':ref(mat_path),
 'history_encoding_prediction':{'future_path':Hpath,'bytes':H,'sha256':Hsha,'construction':'Only exact prepare.history AST dictionary plus exact MAT8 encode and FALSE. No Memory/add_history/provider/prepare call.','operational_file_written':False,'actual_preparation_observed':False},
 'initial_physical_count_with_predicted_history':len(complete),'initial_physical_bytes_with_predicted_history':1879111469+H,
 'preparation_size_baseline_with_null_summary_not_valid_result':base_size,
 'standalone_encoded_field_sizes_not_additive_due_to_nested_indentation':field_sizes,
 'latest_history_utc_successful_result_projection':latest.isoformat(),
 'latest_time_derivation':'Successful later_history requires last <= history.recorded_utc and returns max(last, history.recorded_utc); therefore projected latest equals parsed binding date. No history replay was performed.',
 'binding_encoded_bytes':len(binding_raw),'provider_remainder_after_five_metadata_binding_and_predicted_history_before_preparation_other_U_K_R':14075711-len(binding_raw)-H,
 'summary_envelope_and_complete_preparation_size_pending':True,
 'modeled_history_or_preparation_bytes_written':False,'actual_payload_or_archive_bytes_read':False,'actual_history_or_preparation_issued':False,'provider_or_prepare_or_consumer_called':False,'all_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'history-projection.json',report)
print(json.dumps({'report':str(O/'history-projection.json'),'sha256':hashlib.sha256((O/'history-projection.json').read_bytes()).hexdigest(),'history_predicted_bytes':H,'history_predicted_sha256':Hsha,'null_summary_preparation_size_baseline':base_size,'after_binding_H_before_prepared_other_U_K_R':report['provider_remainder_after_five_metadata_binding_and_predicted_history_before_preparation_other_U_K_R'],'actual_history_written':False,'full_port_complete':False},sort_keys=True))
