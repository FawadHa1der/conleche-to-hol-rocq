"""Independently rederive six inert capture files; never execute a consumer."""
import ast, hashlib, json, sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v10-draft'; O=Path(__file__).parent
G=D/'capture-packet-generation-v1'; H=E/'persistent-string-promotion-boundary-preparation-source-v9'
GENERATION_SHA='908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff'
SOURCE_SHA='39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
checked={}; sizes={}; checks=[]
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def encode(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def raw(path,sha):
 p=Path(path);ck('allowed bounded metadata path: '+str(p),p.is_relative_to(C)or EXTERNAL.get(str(p))==sha)
 ck('ordinary metadata leaf: '+str(p),p.is_file()and not p.is_symlink()and p.stat().st_size<=32*2**20)
 b=p.read_bytes();ck('exact authenticated bytes: '+str(p),hashlib.sha256(b).hexdigest()==sha)
 ck('consistent metadata pin: '+str(p),str(p)not in checked or checked[str(p)]==sha)
 checked[str(p)]=sha;sizes[str(p)]=len(b);return b
def refraw(r):return raw(r['path'],r['sha256'])
def doc(r):return json.loads(refraw(r))
def descriptor(path):return {'path':str(path),'sha256':checked[str(path)]}
def save(name,value):
 b=encode(value);p=O/name
 with p.open('xb')as stream:stream.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
ck('isolated bytecode-free metadata review',bool(sys.flags.isolated and sys.dont_write_bytecode))
generation=json.loads(raw(G/'source-generation.json',GENERATION_SHA))
ck('exact generation schema/issuer',generation['schema']=='promotion_v13_root_capture_packet_source_generation_v1'and generation['issuer']=='root')
for k in ('operational_request_or_acceptance_issued','preparation_or_provider_or_runtime_main_called','runtime_admission','execution_authorization','proof_acceptance','full_port_complete'):ck('generation false '+k,generation[k]is False)
refraw(generation['generator'])
parameters=doc(generation['parameters']); recorded=doc(generation['pure_conservation'])
metadata={p:raw(p,h)for p,h in generation['checked_source_metadata'].items()}
ck('complete exact metadata byte count',sum(map(len,metadata.values()))==generation['source_metadata_buffer_bytes']and sum(map(len,metadata.values()))<=128*2**20)
root=doc(generation['root_source_review']);peer=doc(generation['independent_source_review'])
ck('root explicitly issued source clearance',root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[])
ck('root reviewed exact wrapper and peer',root['source']==generation['source']and root['independent_source_review']==generation['independent_source_review'])
for label,review in [('root',root),('peer',peer)]:
 ck(label+' passed source-only review',review['source_review_passed']is True and review['blocking_findings']==[]and all(review[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
 ck(label+' includes exact wrapper',review['checked_files'].get(generation['source']['path'])==SOURCE_SHA)
ck('fixed selected wrapper source',generation['source']=={'path':str(D/'capture-packet-source-v1/build.py'),'sha256':SOURCE_SHA})
wrapper=refraw(generation['source']);scope={'__name__':'_independent_actual_capture_packet_rederivation','__file__':generation['source']['path']}
exec(compile(wrapper,generation['source']['path'],'exec',dont_inherit=True,optimize=0),scope)
files,conservation=scope['build_packet'](parameters,metadata)
ck('entire pure conservation report identical',encode(conservation)==refraw(generation['pure_conservation']))
ck('exact six generated destinations',len(files)==6 and set(files)==set(generation['outputs']))
output_rows={}
for path,b in sorted(files.items()):
 r=generation['outputs'][path];ck('output exact path '+path,r['path']==path)
 ck('output exact digest and length '+path,hashlib.sha256(b).hexdigest()==r['sha256']and len(b)==r['bytes'])
 ck('output exact actual saved bytes '+path,b==refraw(r))
 output_rows[path]={'sha256':r['sha256'],'bytes':len(b),'byte_identical_to_independent_rederivation':True}
command=json.loads(files[str(H/'command-template.json')]);request=json.loads(files[str(H/'root-request-template.json')]);terminal=json.loads(files[str(H/'terminal-collection-contract.json')])
acceptance=json.loads(files[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')])
ck('unissued nine-element command',len(command['argv'])==9 and command['argv'][-1]is None and all(command[k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')))
ck('acyclic unissued root request',len(request)==10 and request['issued_utc']is None and request['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'),'sha256':None})
ck('full11 terminal and exact timed poll contract',len(terminal['collection_fields'])==11 and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
ck('unchanged closed24 actual acceptance schema',len(acceptance['exact_fields'])==24 and acceptance['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2')
ck('exact actual N/P conserved',conservation['acceptance_parameters']['input_count']==15714 and conservation['acceptance_parameters']['input_bytes']==1879111469)
capture_tree=ast.parse(files[str(H/'prepare.py')]);confirmer_tree=ast.parse(files[str(H/'acceptance/confirm-preparation.candidate.py')])
capture_functions={n.name:n for n in capture_tree.body if isinstance(n,ast.FunctionDef)}
ck('capture source review exact explicit five pins',any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='source_review'and len(n.args)>1 and isinstance(n.args[1],ast.Dict)and len(n.args[1].keys)==5 for n in ast.walk(capture_functions['main'])))
ck('no generated source executed',set(capture_functions)>={'source_review','main','full_prepare','historical_summary_api'}and bool(confirmer_tree.body))
binding=doc(parameters['binding']);selected_history=doc(parameters['selected_history'])
ck('binding observed map count',len(binding['input_refs'])==15714)
ck('history companion exact binding',selected_history['binding']==parameters['binding'])
runtime={p:r['sha256']for p,r in generation['outputs'].items()}
runtime_refs=[request['materializer'],request['materializer_root_source_review']]
for n in capture_tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('HISTORICAL_SUMMARY_SOURCE','HISTORICAL_SUMMARY_POLICY'):runtime_refs.append(ast.literal_eval(n.value))
ck('four additional runtime source refs identified',len(runtime_refs)==4)
for r in runtime_refs:refraw(r);runtime[r['path']]=r['sha256']
ck('exact proposed10 capture runtime authority leaves',len(runtime)==10)
existing={p:h for p,h in runtime.items()if binding['input_refs'].get(p)==h}
additional={p:h for p,h in runtime.items()if p not in binding['input_refs']}
ck('runtime proposal conserves selected source pins',len(existing)==4 and len(additional)==6 and len(existing)+len(additional)==len(runtime))
direct_inputs={parameters[k]['path']:parameters[k]['sha256']for k in ('binding','selected_history')}
ck('direct runtime data refs remain separately accounted',len(direct_inputs)==2 and not(set(direct_inputs)&set(runtime)))
record={'schema':'promotion_v13_actual_capture_packet_independent_rederivation_v1','source_generation':descriptor(G/'source-generation.json'),'parameters':generation['parameters'],'pure_conservation':generation['pure_conservation'],'wrapper_source':generation['source'],'wrapper_root_source_review':generation['root_source_review'],'wrapper_independent_source_review':generation['independent_source_review'],'source_review_passed':True,'blocking_findings':[],'outputs':output_rows,'proposed_runtime_checked_files':dict(sorted(runtime.items())),'proposed_runtime_checked_file_count':len(runtime),'proposed_runtime_bytes':sum(sizes[p]for p in runtime),'proposed_runtime_already_in_initial_selection':dict(sorted(existing.items())),'proposed_runtime_additional_to_initial_selection':dict(sorted(additional.items())),'proposed_runtime_additional_bytes':sum(sizes[p]for p in additional),'separate_direct_authenticated_runtime_inputs':direct_inputs,'separate_direct_authenticated_runtime_input_bytes':sum(sizes[p]for p in direct_inputs),'direct_inputs_future_retention_obligation':'Both direct refs must be retained in U through actual confirmer checked_files and capsule closure; they are not required members of capture root checked_files. This proposal does not omit them from U.','offline_checked_files':dict(sorted(checked.items())),'offline_checked_metadata_bytes':sum(sizes.values()),'checks':checks,'check_count':len(checks),'scope':'Exact metadata/source rederivation only. Runtime map is a proposal pending reader review and root issuance. Offline provenance remains preserved; no final U selection or automatic recursive expansion.','payload_file_contents_read':False,'runtime_consumers_executed':False,'actual_request_issued':False,'actual_preparation_accepted':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
result=save('rederivation.json',record)
print(json.dumps({'rederivation':result,'checks':len(checks),'exact_six':True,'proposed_runtime_count':len(runtime),'proposed_runtime_bytes':record['proposed_runtime_bytes'],'proposed_additional_bytes':record['proposed_runtime_additional_bytes'],'offline_checked_files':len(checked),'runtime_admission':False,'full_port_complete':False},sort_keys=True))
