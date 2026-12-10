"""Independent pure V2 protocol checks, with original source return expressions and fictional bytes only."""
import ast,copy,datetime,hashlib,json,math,shlex,types
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud'
A=C/'evidence/hol-remaining100-completed-audit-post-source-v2'
D=C/'evidence/hol-remaining100-completed-audit-post-independent-source-v2'
S=A/'validate-retained-terminal.py';raw=S.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'
auditor_raw=(C/'review_hol_remaining100_v3.py').read_bytes();snapshot_raw=(C/'hol_remaining100_snapshot_v2.py').read_bytes()
assert hashlib.sha256(auditor_raw).hexdigest()=='20689f1ac7506fbc8303c5910b103dd73315da8946b51ef9cfd882e8378d5c69'
assert hashlib.sha256(snapshot_raw).hexdigest()=='33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa'
ns={'__name__':'independent_pure_protocol','__file__':str(S)}
exec(compile(raw,str(S),'exec'),ns)
checks=[]
def good(name,call):call();checks.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
 try:call()
 except (ValueError,TypeError,KeyError,AssertionError,AttributeError):
  checks.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('accepted '+name)
def need(value):assert value
def changed(value,action):v=copy.deepcopy(value);action(v);return v
argv=['/fictional/python','-I','-B','-c','print("x")']
outcome={'schema':'fictional_outer','bytes':'unicode \u03bb\n\u0000','outer_exit_code':0}
text=ns['canon'](outcome)+'\n'
def collection(chunks,session=1):
 def result(i,s):return {'chunk_id':'fictional'+str(i),'wall_time_seconds':0.125,'original_token_count':len(s),
   'output':s,**({'exit_code':0}if i==len(chunks)-1 else {'session_id':session})}
 start={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':ns['ROOT'],'yield_time_ms':1000,'max_output_tokens':16000},'tool_result':result(0,chunks[0])}
 polls=[{'tool':'write_stdin','arguments':{'session_id':session,'chars':'','yield_time_ms':1000,'max_output_tokens':16000},
  'tool_result':result(i,s),'recorded_utc':'2040-01-01T00:00:%02dZ'%i}for i,s in enumerate(chunks[1:],1)]
 last=polls[-1]if polls else start
 return {'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','recorded_utc':'2040-01-01T00:01:00Z',
  'session_id':session if polls else None,'tool':last['tool'],'arguments':copy.deepcopy(last['arguments']),'tool_result':copy.deepcopy(last['tool_result']),
  'start':start,'collections':polls,'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
def vc(v):return ns['validate_collection'](v,argv,outcome)
good('direct_terminal_exact_return',lambda:need(vc(collection([text]))==text))
for cut in (0,1,len(text)//2,len(text)-1,len(text)):
 good('split_boundary_'+str(cut),lambda n=cut:need(vc(collection([text[:n],text[n:]]))==text))
good('three_returns_with_empty_poll',lambda:vc(collection([text[:3],'',text[3:]])))
base=collection([text[:4],text[4:]])
mutations={
 'boolean_root_session':lambda v:v.update(session_id=True),
 'boolean_start_session':lambda v:v['start']['tool_result'].update(session_id=True),
 'boolean_poll_session':lambda v:v['collections'][0]['arguments'].update(session_id=True),
 'float_poll_session':lambda v:v['collections'][0]['arguments'].update(session_id=1.0),
 'missing_poll':lambda v:v.update(collections=[]),
 'poll_nonempty_input':lambda v:v['collections'][0]['arguments'].update(chars='x'),
 'nonzero_terminal':lambda v:v['collections'][0]['tool_result'].update(exit_code=1),
 'boolean_terminal':lambda v:v['collections'][0]['tool_result'].update(exit_code=False),
 'top_terminal_not_last':lambda v:v['tool_result'].update(chunk_id='invented'),
 'truncated_output':lambda v:v['collections'][0]['tool_result'].update(output='[truncated]'),
 'missing_newline':lambda v:v['collections'][0]['tool_result'].update(output=text[4:-1]),
 'extra_output':lambda v:v['collections'][0]['tool_result'].update(output=text[4:]+'x'),
 'shell_wrapper':lambda v:v['start']['arguments'].update(cmd='bash -c '+v['start']['arguments']['cmd']),
 'tty':lambda v:v['start']['arguments'].update(tty=True),
 'float_token_limit':lambda v:v['start']['arguments'].update(max_output_tokens=16000.0),
 'claimed_proof':lambda v:v.update(proof_acceptance=True),
 'claimed_full_port':lambda v:v.update(full_port_complete=True),
 'lost_terminal':lambda v:v.update(direct_tool_terminal_collected=False),
}
for name,action in mutations.items():bad(name,lambda a=action:vc(changed(base,a)))
multiple=collection([text[:2],text[2:4],text[4:]])
bad('boolean_intermediate_session',lambda:vc(changed(multiple,lambda v:v['collections'][0]['tool_result'].update(session_id=True))))
bad('poll_order_reversed',lambda:vc(changed(multiple,lambda v:v['collections'].reverse())))
bad('direct_terminal_fabricated_session',lambda:vc(changed(collection([text]),lambda v:v.update(session_id=1))))

# Reuse only Snapshot.finish's pure digest and return expression, never its I/O loops.
snapshot_class=next(n for n in ast.parse(snapshot_raw).body if isinstance(n,ast.ClassDef)and n.name=='Snapshot')
finish=next(n for n in snapshot_class.body if isinstance(n,ast.FunctionDef)and n.name=='finish')
digest_node=next(n for n in finish.body if isinstance(n,ast.FunctionDef)and n.name=='digest')
finish_return=next(n for n in finish.body if isinstance(n,ast.Return))
sn={'hashlib':hashlib,'json':json};exec(compile(ast.Module(body=[digest_node],type_ignores=[]),'pure-snapshot-digest','exec'),sn)
def snapshot(files,trees):
 fake=types.SimpleNamespace(files=files,paths={p:['fictional_identity']for p in files},trees=trees)
 return eval(compile(ast.Expression(finish_return.value),'pure-snapshot-return','eval'),{**sn,'self':fake})
inputs={'/fictional/a':'a'*64,'/fictional/b':'b'*64,'/fictional/c':'c'*64}
admission={'input_pins':inputs.copy(),'terminal_input_observations':snapshot(inputs,{})}
concrete={**inputs,'/fictional/extra-runner-input':'d'*64}
def vg(value,expected=inputs,runner=concrete):ns['validate_guard_inputs'](value,expected,runner)
good('real_Snapshot_empty_tree_return_matches_guard',lambda:vg(admission))
good('broader_runner_map_is_permitted',lambda:vg(admission,inputs,{**concrete,'/fictional/another':'e'*64}))
for name,action in {
 'empty_guard_map':lambda v:v.update(input_pins={}),
 'truncated_guard_map':lambda v:v['input_pins'].pop('/fictional/b'),
 'extra_guard_map':lambda v:v['input_pins'].update({'/fictional/extra':'f'*64}),
 'changed_guard_pin':lambda v:v['input_pins'].update({'/fictional/a':'f'*64}),
 'wrong_snapshot_count':lambda v:v['terminal_input_observations'].update(file_count=2),
 'bool_snapshot_count':lambda v:v['terminal_input_observations'].update(file_count=True),
 'wrong_snapshot_file_digest':lambda v:v['terminal_input_observations'].update(files_sha256='f'*64),
 'nonempty_guard_tree':lambda v:v['terminal_input_observations'].update(tree_count=1),
 'bool_guard_tree':lambda v:v['terminal_input_observations'].update(tree_count=False),
 'changed_empty_tree_digest':lambda v:v['terminal_input_observations'].update(trees_sha256='f'*64),
 'atomic_snapshot_claim':lambda v:v['terminal_input_observations'].update(scope='atomic'),
}.items():bad(name,lambda a=action:vg(changed(admission,a)))
bad('empty_expected_guard_map',lambda:vg(admission,{},concrete))
bad('missing_runner_input',lambda:vg(admission,inputs,{'/fictional/a':'a'*64}))
class Retained:
 def __init__(self):self.data={'/fictional/a':b'{}','/fictional/b':b'{"b":1}'}
 def file(self,path,expected=None):
  h=hashlib.sha256(self.data[str(path)]).hexdigest();assert expected is None or expected==h;return h
 def json(self,path,expected=None):self.file(path,expected);return json.loads(self.data[str(path)])
retained=Retained();tracked=ns['TrackedSnapshot'](retained)
good('tracked_file_and_json_exact_map',lambda:(tracked.file('/fictional/a'),tracked.json('/fictional/b'),need(tracked.files=={p:hashlib.sha256(v).hexdigest()for p,v in retained.data.items()})))
good('tracked_repeat_has_no_extra_entry',lambda:(tracked.file('/fictional/a'),need(len(tracked.files)==2)))
retained.data['/fictional/a']=b'{"changed":1}'
bad('tracked_changed_digest',lambda:tracked.file('/fictional/a'))

# Produce a fictional full report from the unchanged auditor's actual return AST.
class PurePath(PurePosixPath):
 def absolute(self):return self
verify=next(n for n in ast.parse(auditor_raw).body if isinstance(n,ast.FunctionDef)and n.name=='verify')
return_node=next(n for n in verify.body if isinstance(n,ast.Return))
frame={'selected_toolchain_frame_sha256':'1'*64,'selected_toolchain_installation_inventory_sha256':'2'*64}
ledger={'terms':{'AXIOM':[None]*3,'DEFINITION':[None]*1557,'REWRITE':[None]*34},'state':{'synthetic_registry':['x','y']},
 'exports':{str(i):None for i in range(516)},'new_definitions_observed':2,'prior_audit_lines_sha256':'3'*64,'prior_audit_line_count':243}
rows=[{'sampled_peak_group_rss_bytes':100+i,'minimum_headroom_bytes':9*2**30-i,'elapsed_seconds':1.0+i/10}for i in range(106)]
refs=[{'path':'/fictional/receipt'+str(i),'sha256':hashlib.sha256(str(i).encode()).hexdigest()}for i in range(106)]
build=PurePath('/fictional/build');auditor_path='/fictional/auditor.py'
env={'contract':types.SimpleNamespace(SCOPE=ns['SCOPE']),'receipts':rows,'ledger':ledger,'result':{'ledger_sha256':'4'*64,'commands':[{'receipt_sha256':r['sha256']}for r in refs]},
 'snapshot':types.SimpleNamespace(files={str(build/'remaining100-result.json'):'5'*64,auditor_path:ns['AUDITOR_SHA']}),
 'build':build,'Path':PurePath,'__file__':auditor_path,'PRODUCER_SHA':ns['PRODUCER_SHA'],'PLAN_SHA':ns['PLAN_SHA'],
 'prior_summary':{'accepted_command_count':124,'resource_samples':300,**frame,'toolchain_frame_inputs':{}},
 'requiredboundary':frame,'samples':212,'bindings':snapshot(inputs,{'/fictional/build':{},'/fictional/evidence':{}})}
report=eval(compile(ast.Expression(return_node.value),'pure-original-auditor-return','eval'),env)
metrics={'new_resource_samples':212,'maximum_sampled_group_rss_bytes':205,'minimum_effective_headroom_bytes':9*2**30-105,'runtime_seconds':11.5}
def finite(v):assert type(v)in(int,float)and math.isfinite(v)and v>=0
def vr(v):return ns['validate_report'](v,ledger,{'toolchain_frame':frame},{'producer_result':{'sha256':'5'*64},'producer_ledger':{'sha256':'4'*64}},refs,finite,metrics)
good('original_auditor_full30field_return_matches_post_validator',lambda:vr(report))
assert len(report)==30
for key in ('new_resource_samples','maximum_sampled_group_rss_bytes','minimum_effective_headroom_bytes','runtime_seconds'):
 bad('changed_positive_metric_'+key,lambda k=key:vr(changed(report,lambda v:v.update({k:v[k]+1}))))
for name,action in {
 'auditor_zero_tree_count':lambda v:v['terminal_observations'].update(tree_count=0),
 'auditor_atomic_snapshot_scope':lambda v:v['terminal_observations'].update(scope='atomic'),
 'receipt_vector_truncated':lambda v:v['all_new_receipt_hashes'].pop(),
 'receipt_vector_reordered':lambda v:v['all_new_receipt_hashes'].reverse(),
 'definition_delta_mismatch':lambda v:v.update(new_definitions_observed=3),
 'registry_count_mismatch':lambda v:v.update(registry_counts={'synthetic_registry':3}),
 'prior_frame_mismatch':lambda v:v['prior_chain'].update(selected_toolchain_frame_sha256='f'*64),
 'prior_count_boolean':lambda v:v['prior_chain'].update(accepted_command_count=True),
 'changed_full_scope':lambda v:v.update(scope='full port accepted'),
 'full_port_claim':lambda v:v.update(full_port_complete=True),
 'proof_claim':lambda v:v.update(port_proof_acceptance=True),
 'historical_registry_claim':lambda v:v.update(historical_registry446_or_stage2_acceptance=True),
 'extra_report_field':lambda v:v.update(extra=True),
}.items():bad(name,lambda a=action:vr(changed(report,a)))
assert S.read_bytes()==raw
result={'schema':'hol_completed_audit_post_independent_pure_tests_v2','validator_sha256':hashlib.sha256(raw).hexdigest(),
 'auditor_source_sha256':hashlib.sha256(auditor_raw).hexdigest(),'snapshot_source_sha256':hashlib.sha256(snapshot_raw).hexdigest(),
 'checks':checks,'positive':sum(c['expected']=='pass'for c in checks),'refusal':sum(c['expected']=='refusal'for c in checks),
 'full_validate_called':False,'actual_metadata_or_original_artifact_read':False,'guard_main_or_snapshot_IO_executed':False,
 'original_auditor_only_return_expression_executed':True,'snapshot_only_digest_and_return_expression_executed':True,
 'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'pure-test-results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k]for k in('validator_sha256','positive','refusal','full_validate_called','actual_metadata_or_original_artifact_read')}))
