"""Static reader-domain and fictional terminal checks; never run a consumer."""
import ast,datetime,hashlib,json,math,shlex,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
L=E/'persistent-string-promotion-boundary-preparation-root-launch-v10'
A=E/'persistent-string-promotion-boundary-preparation-v10'
H=E/'persistent-string-promotion-boundary-preparation-source-v9'
D=E/'persistent-string-promotion-boundary-bindings-v10'
S=E/'persistent-string-promotion-boundary-selection-v10-draft'
checked={};checks=[]
def check(label,value):
 assert value,label
 checks.append(label)
def read(p,h):
 check('explicit metadata path '+str(p),p.is_relative_to(C)and p.is_file()and not p.is_symlink())
 b=p.read_bytes();check('bounded metadata '+str(p),len(b)<16*2**20)
 check('exact metadata hash '+str(p),hashlib.sha256(b).hexdigest()==h);checked[str(p)]=h;return b
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def canonical(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
check('isolated bytecode-free source inspection',sys.flags.isolated and sys.dont_write_bytecode)
confirmer=L/'confirm-preparation.py'
source=read(confirmer,'7bd9e63cbd564c6855c62ec3f1df3f1c8ad97ccac0643b6ec592ffa052b528c3').decode()
post=E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py'
postraw=read(post,'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3')
template_path=H/'root-request-template.json'
request=json.loads(read(template_path,'3afd315c77c0401671d6c3172b626b63df987f4ddb909f9394009d3f43f19bb4'))
contract_path=H/'terminal-collection-contract.json'
contract=json.loads(read(contract_path,'6f943562db81e770b700b3d7fb78570cd3b24d294d0fea9d4a8ed24fe05053a5'))
tree=ast.parse(source)
def anchor(text,line):
 check('exact reader source anchor '+str(line),source.splitlines()[line-1]==text)
anchor("collection=obj(O/'tool-terminal-collection.json');outcome=obj(A/'outcome.json')",70)
anchor("assert collection['start']==obj(O/'start.json')",78)
anchor("for index,poll in enumerate(collection['collections'],1):assert poll==obj(O/('poll-%03d.json'%index))",79)
anchor("assert obj(O/'command-request.json')['arguments']==collection['start']['arguments']",80)
anchor("for descriptor in outcome['files'].values():read(descriptor['path'],descriptor['sha256'])",90)
anchor("validate_initial_preparation_summary(prepared,pins,inventory,history_raw,lambda value:read(pathlib.Path(value['path']),value['sha256']))",122)
anchor("for descriptor in request.values():",123)
anchor("    if type(descriptor)is dict and set(descriptor)=={'path','sha256'}:read(descriptor['path'],descriptor['sha256'])",124)
anchor("read(pathlib.Path(__file__).resolve())",131)
groups={
 'launch_fixed':{str(L/n)for n in ['tool-terminal-collection.json','start.json','command-request.json','confirm-preparation.py']},
 'capture_metadata':{str(A/n)for n in ['outcome.json','checked-input-refs.json','declared-input-refs.json','first-pass.jsonl','second-pass.jsonl','input-inventory.json','metadata-capture.json','source-arguments.json']},
 'capture_source':{str(H/n)for n in ['command-template.json','terminal-collection-contract.json','prepare.py']},
 'prepared_history_result':{str(D/n)for n in ['preparation-result.json','post-disposition-history.json']},
 'binding_companion':{str(S/n)for n in ['boundary-bindings.draft.json','history-selection.json']},
 'root_controls':{str(C/n)for n in ['persistent-string-promotion-boundary-preparation-root-disposition-v10.json','persistent-string-promotion-boundary-preparation-root-source-review-v9.json','persistent-string-promotion-boundary-builder-root-source-review-v8.json']},
 'other_direct_source_contract':{str(post),str(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'),str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')},
 'summary_metadata':{str(E/'persistent-string-promotion-historical-representation-summary-source-v1/summary_contract.py'),str(E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1/fixed-policy-v4.json')}
}
domain=set().union(*groups.values())
check('all eight explicit groups disjoint',sum(map(len,groups.values()))==len(domain)==27)
check('six direct request refs fixed except late runner SHA',len([v for v in request.values()if type(v)is dict and set(v)=={'path','sha256'}])==5)
check('request five descriptor paths subset exact domain',all(v['path']in domain for v in request.values()if type(v)is dict))
check('candidate confirmer is not actual dispatched self',str(H/'acceptance/confirm-preparation.candidate.py')not in domain)
check('root request template is verifier input but not confirmer map',str(template_path)not in domain)
check('eight captured metadata outputs plus two prepared output refs',set(contract['successful_file_keys'])==set(['source_arguments','declared_input_refs','inventory','metadata_capture','history','preparation_result','first-pass.jsonl','second-pass.jsonl','checked_input_refs']))
for q in [0,1,2,26,27,100]:
 polls={str(L/('poll-%03d.json'%i))for i in range(1,q+1)}
 check('q-derived finite acceptance map '+str(q),len(domain|polls)==27+q and not(domain&polls))
names=set('require canon same strict_json integer utc no_acceptance validate_collection'.split())
nodes=[n for n in ast.parse(postraw).body if isinstance(n,ast.FunctionDef)and n.name in names]
check('only eight pure helper functions selected',{n.name for n in nodes}==names)
ns={'ROOT':str(R),'json':json,'math':math,'datetime':datetime,'shlex':shlex}
exec(compile(ast.Module(body=nodes,type_ignores=[]),str(post),'exec'),ns)
argv=['/fictional/python','-I','-B','/fictional/source.py']
outcome={'schema':'fictional-not-runtime','status':'closed'}
stdout=ns['canon'](outcome)+'\n'
def fixture(q,output=stdout):
 # Explicitly fictional in-memory values, never saved as operational artifacts.
 sid=None if q==0 else 90001
 args={'cmd':shlex.join(argv),'workdir':str(R),'max_output_tokens':1000,'yield_time_ms':1000}
 def result(i,terminal):
  r={'chunk_id':'fictional-'+str(i),'wall_time_seconds':0.0,'original_token_count':0,'output':output if terminal else ''}
  r['exit_code'if terminal else 'session_id']=0 if terminal else sid;return r
 start={'tool':'exec_command','arguments':args,'tool_result':result(0,q==0)}
 polls=[]
 for i in range(q):
  polls.append({'tool':'write_stdin','arguments':{'session_id':sid,'chars':'','yield_time_ms':1000,'max_output_tokens':1000},'tool_result':result(i+1,i==q-1),'recorded_utc':'2026-01-01T00:00:00+00:00'})
 last=polls[-1]if polls else start
 return {'schema':'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1','recorded_utc':'2026-01-01T00:00:00+00:00','session_id':sid,'start':start,'collections':polls,**{k:last[k]for k in ['tool','arguments','tool_result']},'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False}
for q in [0,1,3]:
 f=fixture(q);check('full11 accepts actual-shape fictional q '+str(q),ns['validate_collection'](f,argv,outcome)==stdout)
def refuses(label,change):
 f=fixture(2);change(f)
 try:ns['validate_collection'](f,argv,outcome)
 except(Exception):checks.append(label);return
 raise AssertionError(label)
refuses('reject nonmatching session',lambda f:f.update(session_id=90002))
refuses('reject dropped intermediate return causing source mismatch',lambda f:f['collections'].__setitem__(0,{**f['collections'][0],'arguments':{**f['collections'][0]['arguments'],'session_id':90002}}))
refuses('reject early terminal',lambda f:f['start']['tool_result'].update(exit_code=0))
refuses('reject missing successful terminal',lambda f:f['tool_result'].pop('exit_code'))
refuses('reject input on polling stdin',lambda f:f['collections'][0]['arguments'].update(chars='x'))
refuses('reject dispatch inferred from wrong argv',lambda f:f['start']['arguments'].update(cmd='fictional-wrong'))
refuses('reject wrong final output',lambda f:f['tool_result'].update(output='{}\n'))
refuses('reject root positive proof flag',lambda f:f.update(proof_acceptance=True))
printnode=tree.body[-1]
check('actual confirmer final statement is print json dumps',isinstance(printnode,ast.Expr)and isinstance(printnode.value,ast.Call)and isinstance(printnode.value.func,ast.Name)and printnode.value.func.id=='print')
dumps=printnode.value.args[0]
check('actual confirmer uses default json separators/order',isinstance(dumps,ast.Call)and isinstance(dumps.func,ast.Attribute)and dumps.func.attr=='dumps'and dumps.keywords==[])
print_keys=[ast.literal_eval(n)for n in dumps.args[0].keys]
check('eight exact ordered confirmer output keys',print_keys==['path','sha256','checked_files','actual_full_preparation_accepted','input_count','input_bytes_per_pass','prepared_result','history'])
fictional_confirm=dict(zip(print_keys,['/fictional/root.json','0'*64,27,True,15714,1879111469,{'path':'/fictional/prepared.json','sha256':'1'*64},{'path':'/fictional/history.json','sha256':'2'*64}]))
default_stdout=json.dumps(fictional_confirm)+'\n'
check('confirmer actual encoding differs from capture compact encoding',default_stdout!=ns['canon'](fictional_confirm)+'\n')
try:ns['validate_collection'](fixture(0,default_stdout),argv,fictional_confirm)
except Exception:checks.append('unchanged compact validator correctly refuses default confirmer stdout')
else:raise AssertionError('unexpected compatible default stdout')
record={'schema':'promotion_v13_actual_preparation_reader_domain_independent_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','checked_files':checked,'source':ref(confirmer),'unchanged_terminal_validator':ref(post),'checks':checks,'check_count':len(checks),'source_analysis_passed':True,'blocking_findings':[],
 'fixed_root_acceptance_domain':sorted(domain),'group_counts':{k:len(v)for k,v in groups.items()},'group_paths':{k:sorted(v)for k,v in groups.items()},'root_acceptance_domain_equation':'27 + q distinct paths; q is len(authenticated capture full11 collections), not a forecast or a fixed prior poll count.',
 'poll_path_rule':str(L/'poll-%03d.json')+' for each actual preserved collection index 1..q',
 'root_acceptance_map_does_not_include_issuer_resource_quiescence_or_confirmation_collection':True,
 'verifier_extra_inputs_must_be_explicit_root_pinned_metadata_only':True,
 'capture_collection_shape':'Validate all eleven fields with unchanged pinned pure terminal validator; exact source command argv comes from template plus actual request hash. Preserve synchronous null session with zero polls or observed positive session and every collected return.',
 'confirmation_stdout_keys_in_actual_order':print_keys,
 'confirmation_collection_requires_explicit_stdout_specialization':'Preserve every raw actual return. Confirmer line141 uses default json.dumps(dict) insertion order and spaces, whereas pinned validate_collection line404 requires compact sorted canon. A reviewed specialization must change only exact stdout encoding comparison to default json.dumps of an independently reconstructed eight-field output, retain strict decoded equality and all full11/session/chronology/dispatch/exit checks. Never fabricate compact stdout or infer expected argv from returns.',
 'confirmation_expected_values':'Use actual root acceptance path/hash and actual len(root.checked_files), fixed N15714/P1879111469, true actual_full_preparation_accepted, and exact prepared_result/history refs from root. Root acceptance chronology <= actual confirmation collection time must be checked separately.',
 'unresolved_confirmation_control_paths':'Future confirmation collection/command and synchronous issuer receipt/quiescence filenames are not defined by the confirmer. Require explicit reviewed parameter descriptors; do not invent future values.',
 'directory_census_note':'27+q concerns the acceptance map. The separate <=32 root-launch direct-child requirement counts every actual poll/auxiliary file, including confirmation controls; no truncation or evidence pruning.',
 'operational_consumer_or_provider_executed':False,'actual_outputs_or_receipts_read':False,'actual_request_or_acceptance_issued':False,'fictional_terminal_fixtures_only':True,'current_identity_or_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
out=O/'analysis.json'
with out.open('xb')as f:f.write(canonical(record))
print(json.dumps({'analysis':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'checks':len(checks),'fixed_domain':27,'operational_consumer_executed':False,'full_port_complete':False},sort_keys=True))
