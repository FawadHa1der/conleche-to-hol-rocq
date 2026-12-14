"""Independently rederive the six placed capture files; never run their consumers."""
import ast,builtins,copy,hashlib,io,json,os,subprocess,sys
from pathlib import Path
from unittest.mock import patch
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-boundary-selection-v11-draft';OLD=E/'persistent-string-promotion-boundary-selection-v10-draft';H=Path(__file__).parent
CAP=E/'persistent-string-promotion-boundary-preparation-source-v10';OLD_CAP=E/'persistent-string-promotion-boundary-preparation-source-v9';G=D/'capture-packet-generation-v1'
GEN={'path':str(G/'source-generation.json'),'sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'}
OLDGEN={'path':str(OLD/'capture-packet-generation-v1/source-generation.json'),'sha256':'908680e5e0aa73e14fb7458566af2844f861f7a30def833fef4823223e2864ff'}
WRAPPER={'path':str(D/'capture-packet-source-v1/build.draft02.py'),'sha256':'7b40531d5445c4c939c22c758629506cfa33a8642daa57c6db42ce89bcc7e4b3'}
PEER={'path':str(D/'capture-packet-independent-v1/review.json'),'sha256':'0c61a0eca6a46407ced0bff614262cce12b992c211011162250f846d59a84097'}
EXTERNAL={'/workspace/.proof-native/hol-remaining100-success-portable-jobs-v1/20261210T193131-f8900a0be951401b86b5876538ddcc53/receipt.json':'44dd063a918cc1e5935c83691cf2aff100ac5c40d34c3f5d51041d56856aafb9'}
F={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};pins={};sizes={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ck(v,label):
 if not v:raise AssertionError(label)
 checks.append(label)
def read(ref):
 p,h=ref['path'],ref['sha256'];ck(p.startswith(str(C)+'/')or EXTERNAL.get(p)==h,'finite metadata path '+p);b=Path(p).read_bytes();ck(len(b)<=32*2**20,'bounded source metadata leaf '+p);ck(sha(b)==h,'authenticated source bytes '+p);ck(p not in pins or pins[p]==h,'consistent source pin '+p);pins[p]=h;sizes[p]=len(b);return b
def doc(ref):return json.loads(read(ref))
def deny(*a,**k):raise AssertionError('pure packet rederivation attempted external observation or process')
ck(bool(sys.flags.isolated and sys.dont_write_bytecode),'isolated bytecode-free metadata review')
generation=doc(GEN);oldgen=doc(OLDGEN)
ck(generation['schema']=='promotion_v13_retry_capture_packet_root_source_generation_v1'and generation['actual_six_source_files_placed']is True,'exact actual six-file generation')
ck(all(generation[k]is False for k in (*F,'runtime_admission','actual_prepare_or_capture_executed')),'generation supplies no execution/runtime/proof authority')
ck(generation['source']==WRAPPER,'exact reviewed source-packet builder')
root=doc(generation['root_source_clearance']);peer=doc(PEER)
ck(root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[] and root['source']==WRAPPER and root['independent_source_review']==PEER,'root joins exact concrete builder and independent peer')
for label,record in [('root',root),('peer',peer)]:ck(record['source_review_passed']is True and record['blocking_findings']==[] and all(record[k]is False for k in F)and record['checked_files'].get(WRAPPER['path'])==WRAPPER['sha256'],label+' source-only wrapper clearance')
params=doc(generation['parameters']);conservation=generation['conservation']
ck(params==conservation['parameters'],'exact root invocation parameters')
metadata={p:read({'path':p,'sha256':h})for p,h in generation['source_metadata_input_pins'].items()}
ck(len(metadata)==45 and sum(map(len,metadata.values()))==18019184,'exact45 immutable input buffers and18019184bytes')
fixed=peer['required_direct_input_pins'];ck(len(fixed)==35 and all(generation['source_metadata_input_pins'].get(p)==h for p,h in fixed.items()),'all35 independently reviewed direct fixed inputs retained')
obs=json.loads(metadata[params['source_observation']['path']]);dynamic={params[k]['path']:params[k]['sha256']for k in ('source_observation','binding','selected_history','binding_builder_root_review')}
observed={obs[k]['path']:obs[k]['sha256']for k in ('provenance','configuration','declaration','stat_census','driver_root_source_review','independent_source_review')}
ck(len(dynamic)==4 and len(observed)==6 and len(set(fixed)|set(dynamic)|set(observed))==45 and {**fixed,**dynamic,**observed}==generation['source_metadata_input_pins'],'exact fixed35 plus dynamic4 plus observation6 input closure')
outputs=generation['actual_placed_files'];ck(len(outputs)==6 and all(p==v['path']for p,v in outputs.items()),'exact six named output descriptors')
future_dirs={str(CAP),str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11'),str(E/'persistent-string-promotion-boundary-preparation-v11'),str(E/'persistent-string-promotion-boundary-bindings-v10')}
for p in metadata:ck(p not in outputs and not any(p==d or p.startswith(d+'/')for d in future_dirs),'all actual input paths disjoint from packet/runtime outputs '+p)
wrapper=read(WRAPPER);ns={'__name__':'independent_actual_capture_packet_source_derivation','__file__':WRAPPER['path']};exec(compile(wrapper,WRAPPER['path'],'exec',dont_inherit=True,optimize=0),ns)
with patch.object(builtins,'open',deny),patch.object(io,'open',deny),patch.object(os,'open',deny),patch.object(os,'stat',deny),patch.object(os,'lstat',deny),patch.object(os,'system',deny),patch.object(os,'fork',deny),patch.object(subprocess,'Popen',deny):
 files,rederived=ns['build_packet'](params,metadata)
ck(rederived==conservation,'entire independently rederived conservation record matches root')
ck(set(files)==set(outputs)and all(type(b)is bytes for b in files.values()),'exact six held byte buffers only')
rows={}
for p,b in files.items():
 ck(sha(b)==outputs[p]['sha256']and read(outputs[p])==b,'actual placed file byte-identical to guarded rederivation '+p);rows[p]={'sha256':sha(b),'bytes':len(b)}
ck(sum(map(len,files.values()))==47757,'exact six-file total47757bytes')
command=json.loads(files[str(CAP/'command-template.json')]);request=json.loads(files[str(CAP/'root-request-template.json')]);terminal=json.loads(files[str(CAP/'terminal-collection-contract.json')]);acceptance_path=str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json');acceptance=json.loads(files[acceptance_path])
oldfiles={p:read(v)for p,v in oldgen['outputs'].items()};oldparams=doc(oldgen['parameters'])
oldcommand=json.loads(oldfiles[str(OLD_CAP/'command-template.json')]);oldrequest=json.loads(oldfiles[str(OLD_CAP/'root-request-template.json')]);oldterminal=json.loads(oldfiles[str(OLD_CAP/'terminal-collection-contract.json')]);oldacceptance=json.loads(oldfiles[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json')])
for name,old,new,allowed in [('command',oldcommand,command,{'argv','root_request_path'}),('request',oldrequest,request,{'binding','source','runner_root_source_review'}),('terminal',oldterminal,terminal,{'collection_path','outcome_path'}),('acceptance',oldacceptance,acceptance,{'tool_terminal_collection_path'})]:
 ck(set(old)==set(new)and all(old[k]==new[k]for k in old if k not in allowed),'all unretargeted '+name+' fields conserved')
ck(len(command['argv'])==9 and command['argv'][:5]==oldcommand['argv'][:5]and command['argv'][5:8]==[str(CAP/'prepare.py'),outputs[str(CAP/'prepare.py')]['sha256'],outputs[str(CAP/'prepare.py')]['sha256']]and command['argv'][8]is None,'exact baseline interpreter/loader and inert source/hash/request command')
ck(all(command[k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')),'all actual command result/request placeholders NULL')
ck(len(request)==10 and request['issued_utc']is None and request['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':None},'closed ten-field acyclic inert root request')
ck(request['binding']==params['binding']and request['source']==outputs[str(CAP/'prepare.py')],'request exact actual source and binding joins')
ck(terminal['collection_fields']==oldterminal['collection_fields']and len(terminal['collection_fields'])==11 and terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'exact full11 collection and timed polls')
ck(acceptance['exact_fields']==oldacceptance['exact_fields']and len(acceptance['exact_fields'])==24 and acceptance['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','unchanged closed24 acceptance schema')
ck(conservation['acceptance_parameters']['input_count']==15721 and conservation['acceptance_parameters']['input_bytes']==1879160269,'exact actual N/P specialized')
for name,obj in [('command',command),('request',request),('terminal',terminal),('acceptance',acceptance)]:ck(obj['proof_acceptance']is obj['full_port_complete']is False,name+' grants no proof/full authority')

# Compare both consumers with the prior actually placed, reviewed packet. Only
# exact known descriptor/path and N/P constants may change; never execute either.
hash_changes={oldparams[k]['sha256']:params[k]['sha256']for k in ('binding','selected_history')}
for oldpath,oldref in oldgen['outputs'].items():
 newpath=oldpath.replace(str(OLD_CAP),str(CAP)).replace('preparation-acceptance-contract-v10.json','preparation-acceptance-contract-v11.json')
 hash_changes[oldref['sha256']]=outputs[newpath]['sha256']
path_changes=[(str(OLD),str(D)),(OLD.name,D.name),(str(OLD_CAP),str(CAP)),('persistent-string-promotion-boundary-preparation-root-launch-v10','persistent-string-promotion-boundary-preparation-root-launch-v11'),('persistent-string-promotion-boundary-preparation-v10','persistent-string-promotion-boundary-preparation-v11'),('persistent-string-promotion-boundary-preparation-root-disposition-v10.json','persistent-string-promotion-boundary-preparation-root-disposition-v11.json'),('persistent-string-promotion-boundary-preparation-root-source-review-v9.json','persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),('persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json','persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')]
ints={15714:15721,15715:15722,1879111469:1879160269}
class Retarget(ast.NodeTransformer):
 def visit_Constant(self,node):
  value=node.value
  if type(value)is int:value=ints.get(value,value)
  elif type(value)is str:
   value=hash_changes.get(value,value)
   for old,new in path_changes:value=value.replace(old,new)
  return ast.copy_location(ast.Constant(value=value),node)
function_counts={}
for relative in ('prepare.py','acceptance/confirm-preparation.candidate.py'):
 oldraw=oldfiles[str(OLD_CAP/relative)];newraw=files[str(CAP/relative)];ot,nt=ast.parse(oldraw),ast.parse(newraw)
 of={n.name:n for n in ot.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};nf={n.name:n for n in nt.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 ck(of.keys()==nf.keys(),'consumer definitions unchanged '+relative)
 for name in of:ck(ast.get_source_segment(oldraw.decode(),of[name])==ast.get_source_segment(newraw.decode(),nf[name]),'byte-identical consumer body '+relative+':'+name)
 ck(ast.dump(Retarget().visit(copy.deepcopy(ot)),include_attributes=False)==ast.dump(nt,include_attributes=False),'whole consumer AST differs only by exact approved current literals '+relative)
 function_counts[relative]=len(of)
capture_tree=ast.parse(files[str(CAP/'prepare.py')]);functions={n.name:n for n in capture_tree.body if isinstance(n,ast.FunctionDef)}
calls=[n for n in ast.walk(functions['main'])if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='source_review']
ck(len(calls)==2 and sorted(len(n.args[1].keys)for n in calls if len(n.args)>1 and isinstance(n.args[1],ast.Dict))==[1,5],'both exact reader calls preserved: runner5 and MAT1')
runtime={p:v['sha256']for p,v in outputs.items()};extra=[request['materializer'],request['materializer_root_source_review']]
for n in capture_tree.body:
 if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in ('HISTORICAL_SUMMARY_SOURCE','HISTORICAL_SUMMARY_POLICY'):extra.append(ast.literal_eval(n.value))
ck(len(extra)==4,'four exact additional operational source dependencies')
for ref in extra:read(ref);runtime[ref['path']]=ref['sha256']
ck(len(runtime)==10,'exact six-plus-four operational source map')
binding=json.loads(metadata[params['binding']['path']]);history=json.loads(metadata[params['selected_history']['path']])
ck(len(binding['input_refs'])==15721 and history['binding']==params['binding']and len(history['jobs'])==13,'actual binding and13-job companion remain joined')
existing={p:h for p,h in runtime.items()if binding['input_refs'].get(p)==h};additional={p:h for p,h in runtime.items()if p not in binding['input_refs']}
ck(len(existing)==4 and len(additional)==6 and len(existing)+len(additional)==10,'four runtime dependencies already selected; six packet leaves additional')
direct={params[k]['path']:params[k]['sha256']for k in ('binding','selected_history')};ck(len(direct)==2 and not(set(direct)&set(runtime)),'binding/history stay separately explicit direct runtime inputs')
result={'schema':'promotion_v13_actual_retry_capture_packet_independent_rederivation_v1','source_review_passed':True,'blocking_findings':[],'source_generation':GEN,'wrapper_source':WRAPPER,'wrapper_root_source_review':generation['root_source_clearance'],'wrapper_independent_source_review':PEER,'parameters':generation['parameters'],'outputs':rows,'checked_files':dict(sorted(runtime.items())),'runtime_checked_file_count':10,'runtime_checked_bytes':sum(sizes[p]for p in runtime),'runtime_already_in_initial_selection':dict(sorted(existing.items())),'runtime_additional_to_initial_selection':dict(sorted(additional.items())),'runtime_additional_bytes':sum(sizes[p]for p in additional),'separate_direct_authenticated_runtime_inputs':direct,'separate_direct_authenticated_runtime_input_bytes':sum(sizes[p]for p in direct),'later_U_retention_obligation':'Binding and selected history must be retained in U through actual confirmer checked_files and capsule closure. Later issuer/control/dispatched-confirmer pins also remain explicit obligations; no final U is selected here.','offline_checked_files':dict(sorted(pins.items())),'offline_checked_metadata_bytes':sum(sizes.values()),'function_body_counts':function_counts,'check_count':len(checks),'checks':checks,'all_six_bytes_and_entire_conservation_rederived':True,'source_or_confirmer_consumers_executed':False,'actual_request_or_acceptance_issued':False,'payload_contents_or_current_absence_observed':False,'final_U_selected':False,'runtime_admission':False,**F}
rb=enc(result)
with(H/'rederivation.json').open('xb')as f:f.write(rb)
peer={'schema':'promotion_v13_actual_retry_capture_packet_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'blocking_findings':[],'source':outputs[str(CAP/'prepare.py')],'command_template':outputs[str(CAP/'command-template.json')],'checked_files':dict(sorted(runtime.items())),'checked_file_count':10,'exact_six_output_rederivation':{'path':str(H/'rederivation.json'),'sha256':sha(rb)},'source_generation':GEN,'offline_wrapper_review':PEER,'separate_direct_authenticated_runtime_inputs':direct,'later_U_retention_obligation':result['later_U_retention_obligation'],'actual_N':15721,'actual_P_stat_only':1879160269,'all_consumer_function_bodies_unchanged':True,'full11_terminal_contract_preserved':True,'closed24_acceptance_schema_preserved':True,'exact_loader_and_null_issuance_fields_preserved':True,'actual_consumer_or_issuer_executed':False,'actual_request_or_acceptance_issued':False,'final_U_selected':False,'runtime_admission':False,'scope':'Actual six-source capture packet review only. Operational map is exactly six files plus MAT source/root and summary source/policy. Offline evidence and direct runtime input obligations remain separately bound. Root issuance, phase admission, actual capture and final recursive audits are separate.',**F}
b=enc(peer)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':sha(b),'review_bytes':len(b),'rederivation_sha256':sha(rb),'checks':len(checks),'operational_pins':len(runtime),'operational_bytes':sum(sizes[p]for p in runtime),'packet_bytes':sum(map(len,files.values())),'direct_runtime_input_bytes':sum(sizes[p]for p in direct),'offline_pins':len(pins),'source_only':True,**F},sort_keys=True))
