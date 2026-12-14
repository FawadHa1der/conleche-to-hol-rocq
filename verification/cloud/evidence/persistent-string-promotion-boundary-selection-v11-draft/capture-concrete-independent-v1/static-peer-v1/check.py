"""Read-only source/metadata comparison; no generated module is imported or executed."""
import ast,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
D=E/'persistent-string-promotion-boundary-selection-v11-draft';OD=E/'persistent-string-promotion-boundary-selection-v10-draft'
H=E/'persistent-string-promotion-boundary-preparation-source-v10';OH=E/'persistent-string-promotion-boundary-preparation-source-v9'
OUT=D/'capture-concrete-independent-v1/static-peer-v1'
G={'path':str(D/'capture-packet-generation-v1/source-generation.json'),'sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'}
ROOT={'path':str(C/'persistent-string-promotion-v13-capture-packet-root-source-review-v2.json'),'sha256':'e5091d2fea7000973947e399c7fab2288657d76bb1bbda77d958fa55d1e9a9bd'}
OLD={'path':str(OD/'capture-concrete-independent-v1/review.json'),'sha256':'633c4cf6ea213d9dfbe5f26c2c413aad771fa4d2505b8be05aeba6993a67f5cb'}
seen={};checks=[]
def check(label,value):
 assert value,label;checks.append(label)
def read(ref):
 b=Path(ref['path']).read_bytes();check('exact SHA '+ref['path'],hashlib.sha256(b).hexdigest()==ref['sha256'])
 check('consistent pin '+ref['path'],ref['path']not in seen or seen[ref['path']]['sha256']==ref['sha256']);seen[ref['path']]={'sha256':ref['sha256'],'bytes':len(b)};return b
def enc(v):return (json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
g=json.loads(read(G));root=json.loads(read(ROOT));prior=json.loads(read(OLD))
check('actual generator root join',g['root_source_clearance']==ROOT)
check('actual six source files placed without runtime credit',g['actual_six_source_files_placed']is True and all(g[k]is False for k in ('actual_prepare_or_capture_executed','execution_authorization','proof_acceptance','full_port_complete','runtime_admission')))
files={p:read(v)for p,v in g['actual_placed_files'].items()};check('six actual files',len(files)==6)
oldfiles={}
for leaf in ('prepare.py','acceptance/confirm-preparation.candidate.py','command-template.json','root-request-template.json','terminal-collection-contract.json'):
 p=str(OH/leaf);oldfiles[leaf]=read({'path':p,'sha256':prior['offline_checked_files'][p]})
op=str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json');oldfiles['acceptance']=read({'path':op,'sha256':prior['offline_checked_files'][op]})
newcmd=json.loads(files[str(H/'command-template.json')]);newreq=json.loads(files[str(H/'root-request-template.json')]);newterm=json.loads(files[str(H/'terminal-collection-contract.json')]);newaccept=json.loads(files[str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')])
oldcmd=json.loads(oldfiles['command-template.json']);oldreq=json.loads(oldfiles['root-request-template.json']);oldterm=json.loads(oldfiles['terminal-collection-contract.json']);oldaccept=json.loads(oldfiles['acceptance'])
params=g['conservation']['parameters'];binding_raw=read(params['binding']);binding=json.loads(binding_raw);history_raw=read(params['selected_history']);history=json.loads(history_raw)
oldbinding=oldreq['binding'];newbinding=params['binding'];oldhistory={'path':str(OD/'history-selection.json'),'sha256':prior['separate_required_runtime_data_inputs'][str(OD/'history-selection.json')]}
oldN,oldP,newN,newP=15714,1879111469,15721,1879160269
pairs={
 str(OH/'prepare.py'):str(H/'prepare.py'),str(E/'persistent-string-promotion-boundary-preparation-v10'):str(E/'persistent-string-promotion-boundary-preparation-v11'),
 str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v10.json'):str(C/'persistent-string-promotion-boundary-preparation-root-disposition-v11.json'),
 str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v9.json'):str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),
 oldbinding['path']:newbinding['path'],oldbinding['sha256']:newbinding['sha256'],oldN:newN,oldP:newP,
 str(E/'persistent-string-promotion-boundary-preparation-root-launch-v10'):str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11'),str(OH):str(H),
 'persistent-string-promotion-boundary-preparation-root-disposition-v10.json':'persistent-string-promotion-boundary-preparation-root-disposition-v11.json',
 hashlib.sha256(oldfiles['command-template.json']).hexdigest():g['actual_placed_files'][str(H/'command-template.json')]['sha256'],
 hashlib.sha256(oldfiles['terminal-collection-contract.json']).hexdigest():g['actual_placed_files'][str(H/'terminal-collection-contract.json')]['sha256'],
 str(Path(oldbinding['path']).relative_to(E)):str(Path(newbinding['path']).relative_to(E)),
 str(Path(oldhistory['path']).relative_to(E)):str(Path(params['selected_history']['path']).relative_to(E)),oldhistory['sha256']:params['selected_history']['sha256'],
 'persistent-string-promotion-boundary-preparation-acceptance-contract-v10.json':'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json',
 hashlib.sha256(oldfiles['acceptance']).hexdigest():g['actual_placed_files'][str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json')]['sha256'],oldN+1:newN+1,
}
for leaf in ('input-inventory.json','declared-input-refs.json','checked-input-refs.json'):pairs[str(E/'persistent-string-promotion-boundary-preparation-v10'/leaf)]=str(E/'persistent-string-promotion-boundary-preparation-v11'/leaf)
def masked(raw,nodes):
 lines=raw.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 for node in sorted(nodes,key=lambda n:(n.lineno,n.col_offset),reverse=True):
  a=offsets[node.lineno-1]+node.col_offset;b=offsets[node.end_lineno-1]+node.end_col_offset;raw=raw[:a]+b'__APPROVED_LITERAL__'+raw[b:]
 return raw
comparison={}
for leaf,expected in [('prepare.py',11),('acceptance/confirm-preparation.candidate.py',21)]:
 a=oldfiles[leaf];b=files[str(H/leaf)];ta=ast.parse(a);tb=ast.parse(b);oldnodes=[];newnodes=[];deltas=[]
 def compare(x,y):
  if isinstance(x,ast.Constant)and isinstance(y,ast.Constant):
   if type(x.value)is not type(y.value)or x.value!=y.value:
    check(leaf+' allowed literal at '+str(x.lineno),x.value in pairs and type(pairs[x.value])is type(y.value)and pairs[x.value]==y.value)
    oldnodes.append(x);newnodes.append(y);deltas.append({'old':x.value,'new':y.value,'old_line':x.lineno,'new_line':y.lineno})
   return
  assert type(x)is type(y),'AST node type changed'
  if isinstance(x,ast.AST):
   assert x._fields==y._fields
   for field in x._fields:compare(getattr(x,field),getattr(y,field))
  elif isinstance(x,list):
   assert len(x)==len(y)
   for u,v in zip(x,y):compare(u,v)
  else:assert x==y,'nonliteral AST field changed'
 compare(ta,tb);check(leaf+' exact literal change count',len(deltas)==expected)
 check(leaf+' all nonliteral source bytes conserved',masked(a,oldnodes)==masked(b,newnodes))
 fa={n.name:n for n in ta.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};fb={n.name:n for n in tb.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};check(leaf+' exact function/class domain',set(fa)==set(fb))
 for name in fa:check(leaf+' unchanged body '+name,ast.get_source_segment(a.decode(),fa[name])==ast.get_source_segment(b.decode(),fb[name]))
 comparison[leaf]={'all_nonliteral_source_bytes_unchanged':True,'all_other_AST_unchanged':True,'unchanged_functions_and_classes':sorted(fa),'literal_changes':deltas,'literal_change_count':len(deltas)}
json_deltas={}
for label,old,new,expected in [('command',oldcmd,newcmd,{'argv','root_request_path'}),('request',oldreq,newreq,{'binding','source','runner_root_source_review'}),('terminal',oldterm,newterm,{'collection_path','outcome_path'}),('acceptance',oldaccept,newaccept,{'tool_terminal_collection_path'})]:
 check(label+' closed keys unchanged',set(old)==set(new));changed={k for k in old if type(old[k])is not type(new[k])or old[k]!=new[k]};check(label+' exact changed fields',changed==expected);json_deltas[label]=sorted(changed)
check('exact preserved interpreter/loader',newcmd['argv'][:5]==oldcmd['argv'][:5])
check('command9 exact source join and request hash NULL',len(newcmd['argv'])==9 and newcmd['argv'][5:8]==[str(H/'prepare.py'),g['actual_placed_files'][str(H/'prepare.py')]['sha256'],g['actual_placed_files'][str(H/'prepare.py')]['sha256']]and newcmd['argv'][8]is None)
check('all actual command placeholders NULL',all(newcmd[k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')))
check('request10 issued UTC and runner hash NULL',len(newreq)==10 and newreq['issued_utc']is None and newreq['runner_root_source_review']=={'path':str(C/'persistent-string-promotion-boundary-preparation-root-source-review-v10.json'),'sha256':None})
check('terminal full11 and timed poll fields',len(newterm['collection_fields'])==11 and newterm['collection_fields']==oldterm['collection_fields']and newterm['poll_fields']==['tool','arguments','tool_result','recorded_utc'])
check('closed24 unchanged V2 actual acceptance',len(newaccept['exact_fields'])==24 and newaccept['exact_fields']==oldaccept['exact_fields']and newaccept['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2')
check('actual acceptance v8 unchanged',newaccept['future_record_path']==oldaccept['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'))
for label,doc in [('command',newcmd),('request',newreq),('terminal',newterm),('acceptance',newaccept)]:check(label+' false proof/full flags',doc['proof_acceptance']is doc['full_port_complete']is False)
tree=ast.parse(files[str(H/'prepare.py')]);constants={n.targets[0].id:n.value for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
refs=[newreq['materializer'],newreq['materializer_root_source_review'],ast.literal_eval(constants['HISTORICAL_SUMMARY_SOURCE']),ast.literal_eval(constants['HISTORICAL_SUMMARY_POLICY'])]
operational={p:v['sha256']for p,v in g['actual_placed_files'].items()};sizes={p:len(b)for p,b in files.items()}
for d in refs:
 check('additional operational pin distinct '+d['path'],d['path']not in operational);operational[d['path']]=d['sha256'];sizes[d['path']]=len(read(d))
check('operational exact10',len(operational)==10)
existing={p:h for p,h in operational.items()if binding['input_refs'].get(p)==h};additional={p:h for p,h in operational.items()if p not in binding['input_refs']}
check('existing4 plus new6 exact partition',len(existing)==4 and len(additional)==6 and set(additional)==set(files)and set(existing)|set(additional)==set(operational))
check('source parameters actual N/P',len(binding['input_refs'])==newN and g['conservation']['acceptance_parameters']['input_count']==newN and g['conservation']['acceptance_parameters']['input_bytes']==newP)
check('previously missing syntax freeze selected',binding['input_refs'][str(E/'name-string-preparation-v7-syntax-candidate-v1/freeze.json')]=='f8f4e89bf5feb503fe58c9a2230005dd04c4bda571a1d1df9a4f1747bd7f1f3c')
check('history13/704/68 retained',history['binding']==params['binding']and len(history['jobs'])==13 and len(history['leaders'])==704 and len(history['control_pids'])==68)
main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main');calls=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='source_review'];callmap={ast.literal_eval(n.args[2]):len(n.args[1].keys)for n in calls}
check('separate runner5 and MAT1 reader checks',len(calls)==2 and callmap=={'capture runner':5,'materializer V3':1})
direct={params[k]['path']:params[k]['sha256']for k in ('binding','selected_history')};check('direct binding/history separate from operational map',len(direct)==2 and set(direct).isdisjoint(operational))
report={'schema':'promotion_v13_actual_capture_six_static_peer_review_v1','source_generation':G,'builder_root_source_review':ROOT,'prior_concrete_review':OLD,'scoped_source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'actual_six_pins':g['actual_placed_files'],'actual_six_bytes':sum(map(len,files.values())),'python_conservation':comparison,'JSON_changed_fields':json_deltas,'operational_checked_files_proposal':dict(sorted(operational.items())),'operational_count':len(operational),'operational_bytes':sum(sizes.values()),'already_in_initial_selection':existing,'additional_to_initial_selection':additional,'additional_bytes':sum(sizes[p]for p in additional),'direct_runtime_inputs_retained_separately':direct,'direct_runtime_input_bytes':len(binding_raw)+len(history_raw),'future_retention_obligation':'Both direct inputs remain required in U through actual confirmer checked_files and capsule closure. The candidate confirmer and future dispatched confirmer are distinct paths. This map proposal is not a final U selection.','reader_call_classification':callmap,'inert_command9_request10_terminal11_acceptance24':True,'actual_N':newN,'stat_derived_P':newP,'history_jobs_leaders_controls':[13,704,68],'failed_inspection_preserved':{'chunk_id':'641918','exit_code':1,'classification':'Inspection harness assumption, not candidate failure','incorrect_assertion':'assert len(sourcecalls)==1 and len(sourcecalls[0].args[1].keys)==5','correction':'Two calls: capture runner requires5; materializer V3 requires1.','clarifying_observation':'ca77fb','corrected_prior_read_only_pass':'f6ba6b'},'observed_offline_analysis_inputs':dict(sorted(seen.items())),'scope':'Independent actual-byte hashes, AST/function/source-byte conservation, metadata invariants and explicit operational-map proposal. No generated source or pure generator is executed in this packet. Parent performs independent pure packet rederivation separately.','offline_audit_only':True,'positive_root_runtime_authority_issued':False,'actual_source_review_map_issued':False,'final_U_selected':False,'generated_sources_executed':False,'provider_or_consumer_executed':False,'actual_request_or_acceptance_issued':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=OUT/'review.json';assert not p.exists();b=enc(report);p.write_bytes(b)
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'checks':len(checks),'function_class_counts':{k:len(v['unchanged_functions_and_classes'])for k,v in comparison.items()},'literal_change_counts':{k:v['literal_change_count']for k,v in comparison.items()},'operational_count':10,'operational_bytes':sum(sizes.values()),'six_added_bytes':sum(sizes[p]for p in additional),'generated_sources_executed':False,'full_port_complete':False},sort_keys=True))
