"""Static next-attempt destination analysis; no generators or consumers run."""
import ast,hashlib,json,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
D=E/'persistent-string-promotion-boundary-selection-v10-draft'
P=E/'persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1'
sources={
 'materializer':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'provider':(P/'provider.draft09.py','b55630fa703309092b4cbbbf21e90287d89aca7ac570bfb652ac7fe0e5095ce3'),
 'policy':(P/'fixed-policy-v4.json','de41922a25350051238bf6a196da734f0f357e28d9cc8497442f0bb1d24b4d43'),
 'downstream':(E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py','3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'),
 'known_parameters':(E/'persistent-string-promotion-v13-downstream-summary-integration-source-v1/PARAMETERS.known.json','6340fae368ddf7a122e78c48a58f300da76ee1d8a4bec58831f3a4511067ed29'),
 'path_proposal':(E/'persistent-string-promotion-v13-root-path-proposal-v1/paths.json','bd36b9ea0041cd2ceedac014f20bec0a0d1c0337fd6606e57f6b4eb1ccc58f86'),
 'capture_wrapper':(D/'capture-packet-source-v1/build.py','39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'),
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v9/prepare.py','925277ef910d02dfdeb7f1d8ebb01ad23ad807d52c6aea8c870a91a926e8bbd8'),
 'collector':(E/'persistent-string-promotion-final-absence-source-v7/collector.py','4a0eac1e2c6fd5dac4d99bbe8aa7527a715613040bc60fc6a21f3d93485520c6'),
 'writer_boundary_wrapper':(D/'boundary-writer-packet-source-v1/build.draft02.py','94992ab45e7ee89abb1a6e048ae742625edb9df2ae19f8971a85a1e97e8a44da'),
 'capsule_wrapper':(E/'persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1/build.draft05.py','fee660bebbf710a594b8650db494cb28072c1f8f764fd0f8f2870b523652a1ec'),
 'role_contract':(D/'role-static-contract-v1/contract-v2.json','f337ea7bede08bcaa53c15ec032db92eec0334870c32424a19554b4cac72a83e')}
checked={};raws={};checks=[];anchors=[]
def ck(label,value):
 assert value,label
 checks.append(label)
def read(p,h):
 ck('fixed source ordinary leaf '+str(p),p.is_relative_to(C)and p.is_file()and not p.is_symlink())
 b=p.read_bytes();ck('fixed source metadata bounded '+str(p),len(b)<16*2**20)
 ck('fixed source digest '+str(p),hashlib.sha256(b).hexdigest()==h);checked[str(p)]=h;return b
def anchor(role,text):
 lines=raws[role].decode().splitlines();hits=[i for i,line in enumerate(lines,1)if text in line]
 ck('exact unique source anchor '+role+': '+text,len(hits)==1)
 anchors.append({'source':role,'path':str(sources[role][0]),'sha256':sources[role][1],'line':hits[0],'literal':lines[hits[0]-1]})
def enc(v):return(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
ck('isolated bytecode-free source analysis',sys.flags.isolated and sys.dont_write_bytecode)
for role,(p,h)in sources.items():raws[role]=read(p,h)
dest10=str(E/'persistent-string-promotion-boundary-bindings-v10');dest11=str(E/'persistent-string-promotion-boundary-bindings-v11')
mat=ast.parse(raws['materializer'])
values={'E':str(E)}
def evaluate(n):
 if isinstance(n,ast.Constant)and type(n.value)is str:return n.value
 if isinstance(n,ast.Name)and n.id in values:return values[n.id]
 if isinstance(n,ast.BinOp)and isinstance(n.op,ast.Add):return evaluate(n.left)+evaluate(n.right)
 raise ValueError('nonliteral destination expression')
for name in ['OUTPUT','HISTORY_PATH','GATE_PATH']:
 nodes=[n for n in mat.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name]
 ck('one fixed materializer destination assignment '+name,len(nodes)==1);values[name]=evaluate(nodes[0].value)
ck('MAT8 destination remains v10',values['OUTPUT']==dest10)
ck('MAT8 exact H/gate paths',values['HISTORY_PATH']==dest10+'/post-disposition-history.json'and values['GATE_PATH']==dest10+'/root-one-shot-gate.json')
ck('capture-only v11 retarget would conflict with returned H',values['HISTORY_PATH']!=dest11+'/post-disposition-history.json')
for role,text in [('materializer',"OUTPUT = E+'/persistent-string-promotion-boundary-bindings-v10'"),('materializer',"HISTORY_PATH=OUTPUT+'/post-disposition-history.json'"),('materializer',"GATE_PATH=OUTPUT+'/root-one-shot-gate.json'"),('materializer',"return {'path':HISTORY_PATH,'sha256':h}"),('materializer',"history_ref=memory.add_history(history)"),('materializer',"legacy['v9_validate_observed_input_closure'](snapshot,GATE_PATH,memory.pins)"),('materializer',"raw=encode(gate);gate_ref={'path':GATE_PATH,'sha256':digest(raw)}"),('materializer',"'guard_source':ref('guard'),'guard_arguments':[GATE_PATH,gate_ref['sha256']]"),('capture',"history_ref=ref(DEST/'post-disposition-history.json',digest(history_raw))"),('capture',"need(result['history_ref']==history_ref,'exact production history reference')"),('capture',"absent(DEST);inventory,total=preflight(binding['input_refs'])"),('capture',"absent(DEST);DEST.mkdir(exist_ok=False)"),('collector',"PREPARED=E/'persistent-string-promotion-boundary-bindings-v10/preparation-result.json'"),('collector',"HISTORY=E/'persistent-string-promotion-boundary-bindings-v10/post-disposition-history.json'"),('collector',"history_ref['path']==str(HISTORY)"),('collector',"prepared_ref['path']==str(PREPARED)"),('provider',"_need(all(self._pins.get(p)==h for p,h in required.items()),'complete fixed physical baseline')"),('provider',"_need(type(buffers)is dict and set(buffers)==set(pins),'all physical buffers and pins required')"),('downstream',"((p['capture']['DEST'], p['writer']['DEST'], 'preparation/writer destination')"),('downstream',"p['boundary']['GATE'] == p['writer']['DEST'] + '/root-one-shot-gate.json'"),('capture_wrapper',"acceptance.update(future_record_path=ACCEPTANCE,history_path=paths['DEST']+'/post-disposition-history.json'"),('writer_boundary_wrapper',"null_paths={'root_source_review':paths['boundary']['ROOT_REVIEW'],'original_preparation':paths['capture']['DEST']+'/preparation-result.json'"),('writer_boundary_wrapper',"'collector':{'path':E+'/persistent-string-promotion-final-absence-source-v7/collector.py'"),('capsule_wrapper',"'preparation_result':proposed['capture']['DEST']+'/preparation-result.json'")]:anchor(role,text)
policy=json.loads(raws['policy']);known=json.loads(raws['known_parameters']);proposal=json.loads(raws['path_proposal']);contract=json.loads(raws['role_contract'])
ck('fixed policy has no v10 or v11 destination literal',dest10.encode()not in raws['policy']and dest11.encode()not in raws['policy'])
ck('neither proposed current H path in required baseline',dest10+'/post-disposition-history.json'not in policy['required_physical_base']and dest11+'/post-disposition-history.json'not in policy['required_physical_base'])
ck('fixed provider does not hardcode either output destination',dest10.encode()not in raws['provider']and dest11.encode()not in raws['provider'])
ck('known parameters pin exact MAT8',known['dependencies']['materializer']=={'path':str(sources['materializer'][0]),'sha256':sources['materializer'][1]})
ck('generic known destination parameters still unresolved',known['paths']['capture']['DEST']is None and known['paths']['writer']['DEST']is None)
for obj,label in [(proposal,'proposal'),(contract,'static role contract')]:
 ck(label+' retains consistent v10 writer/capture/gate',obj['paths']['capture']['DEST']==obj['paths']['writer']['DEST']==dest10 and obj['paths']['boundary']['GATE']==dest10+'/root-one-shot-gate.json')
record={'schema':'promotion_v13_next_capture_destination_independent_source_analysis_v1','reviewer':'/root/control_actual_recovery/actual_verifier_peer','checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'source_anchors':anchors,'source_analysis_passed':True,'blocking_findings':[],
 'recommended_minimum_destination':dest10,'alternative_destination_examined':dest11,
 'recommendation_conditions':['Root has separately observed the failed v10 attempt created neither destination nor H/preparation artifacts. This source analysis does not perform a current absence scan.','Keep all v10 attempt, request, tool terminal, failure and source evidence unchanged; allocate fresh capture attempt/source/request/review/launch identifiers and a new complete binding/source selection.','Preserve runtime absent(DEST) before capture and before exclusive mkdir. If destination is occupied, refuse rather than overwrite.'],
 'materializer_hardcoded_paths':{k:values[k]for k in ['OUTPUT','HISTORY_PATH','GATE_PATH']},
 'capture_only_destination_change_is_invalid':True,'fixed_policy_requires_current_H_path_literal':False,'provider_requires_all_fixed_physical_baseline_with_complete_supplied_extra_buffers':True,
 'keep_v10_consequence':'MAT8 and its reviewed H/gate equations, fixed provider policy, known MAT dependency, and collectorV7 preparation/history paths can remain unchanged. Fresh capture and later controls still require exact source and descriptor review for the new attempt/binding/census.',
 'change_to_v11_consequence':'Requires a new MAT source defining OUTPUT/HISTORY_PATH/GATE_PATH and new MAT source review pins, updated known materializer descriptors and all concrete capture/writer/boundary dependencies, a new collector source/root/templates for v11 H/preparation, updated proposal/static contract and capsule/acceptance paths. Recompute physical closure and budgets. Merely retargeting capture DEST fails the existing exact history_ref comparison. The fixed historical provider policy has no current H literal, so changing it solely for DEST is unsupported; any separate required-base change must be justified independently.',
 'policy_required_base_contains_current_materializer_path':str(sources['materializer'][0])in policy['required_physical_base'],
 'missing_syntax_freeze_selection_extension_not_solved_by_destination_change':True,
 'actual_failure_or_output_payload_read':False,'current_destination_absence_checked':False,'actual_generator_or_consumer_called':False,'new_operational_paths_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'analysis.json').open('xb')as f:f.write(enc(record))
print(json.dumps({'analysis':str(O/'analysis.json'),'sha256':hashlib.sha256(enc(record)).hexdigest(),'checks':len(checks),'source_files':len(checked),'source_anchors':len(anchors),'no_operational_calls':True,'full_port_complete':False},sort_keys=True))
