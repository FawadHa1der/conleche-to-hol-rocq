"""Pure retry issuer source derivation. Never import/execute the issuer or issue a request."""
import ast,copy,hashlib,json,math,re
from pathlib import PurePosixPath
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence'
D=E+'/persistent-string-promotion-boundary-selection-v11-draft'
CAPTURE=E+'/persistent-string-promotion-boundary-preparation-source-v10'
LAUNCH=E+'/persistent-string-promotion-boundary-preparation-root-launch-v11'
REVIEW=C+'/persistent-string-promotion-boundary-preparation-root-source-review-v10.json'
REQUEST=C+'/persistent-string-promotion-boundary-preparation-root-disposition-v11.json'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
FIXED={
 'adapter':{'path':E+'/persistent-string-promotion-v13-control-adapter-source-v1/build.draft02.py','sha256':'ff6c53226d00b23c3c18f869cbead411806bdf81ba8b0980227d07e01b577f87'},
 'adapter_root':{'path':C+'/persistent-string-promotion-v13-control-adapter-root-source-review-v1.json','sha256':'fe225fd04e2aca219b1ab996977d5c70f2650ccc602f924aa4da2925857d29e6'},
 'adapter_peer':{'path':E+'/persistent-string-promotion-v13-control-adapter-independent-v1/final-review.json','sha256':'c1e01451adce17fd32015bd49792ccc099aef81e5a50cca2188a461d1cb5c745'},
 'baseline':{'path':E+'/persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py','sha256':'5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34'},
 'old_issuer':{'path':E+'/persistent-string-promotion-boundary-selection-v10-draft/capture-issuer-generation-v1/issue-request.held.py','sha256':'90a6a3fcc5ab86762928af4f8944381f5f4782e12da831bf7ac52c78f5a13396'},
 'proposal':{'path':E+'/persistent-string-promotion-v13-root-path-proposal-v2/paths.json','sha256':'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'},
 'old_command':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/command-template.json','sha256':'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2'},
 'generation':{'path':D+'/capture-packet-generation-v1/source-generation.json','sha256':'5ec9fb0c1776e25c201eaa4f0ae91d3080469e67061a6b5ca1a9d20d98cce5e4'}
}
def need(v,m):
 if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def descriptor(v):
 need(type(v)is dict and set(v)=={'path','sha256'},'closed descriptor');p,h=v['path'],v['sha256']
 need(type(p)is str and p.startswith(C+'/')and len(p)<=4096 and str(PurePosixPath(p))==p and '\x00'not in p and '\\'not in p and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in p[1:].split('/')),'canonical cloud metadata path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'complete lowercase SHA256');return p,h
def pairs(rows):
 out={}
 for k,v in rows:need(type(k)is str and k not in out,'duplicate JSON key');out[k]=v
 return out
def floating(x):
 v=float(x);need(math.isfinite(v),'finite JSON float');return v
def strict(raw):return json.loads(raw,object_pairs_hook=pairs,parse_float=floating,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('nonfinite JSON')))
def encode(v):return(json.dumps(v,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
class Metadata:
 def __init__(self,buffers):
  need(type(buffers)is dict and all(type(p)is str and type(b)is bytes and len(b)<=16*2**20 for p,b in buffers.items())and sum(map(len,buffers.values()))<=128*2**20,'bounded immutable source metadata');self.buffers=buffers;self.checked={}
 def raw(self,ref):
  p,h=descriptor(ref);b=self.buffers.get(p);need(type(b)is bytes and digest(b)==h,'exact metadata '+p);need(p not in self.checked or self.checked[p]==h,'metadata hash conflict');self.checked[p]=h;return b
 def doc(self,ref):return strict(self.raw(ref))
def clearance(m,root_ref,peer_ref,source):
 descriptor(root_ref);descriptor(peer_ref);need(root_ref['path']!=peer_ref['path'],'distinct source root/peer');root=m.doc(root_ref);peer=m.doc(peer_ref)
 need(root['issuer']=='root'and root['independent_source_review']==peer_ref,'exact root/peer join')
 for record in(root,peer):
  need(record['source_review_passed']is True and record['blocking_findings']==[]and all(record[k]is False for k in FALSE),'positive source-only review')
  need(record['checked_files'].get(source['path'])==source['sha256'],'review checks exact component source')
 return root,peer
def replace_proposal(raw):
 text=raw.decode();tree=ast.parse(text);nodes=[x for x in tree.body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id=='PROPOSAL'];need(len(nodes)==1,'one adapter proposal assignment');v=nodes[0].value;lines=raw.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 a=offsets[v.lineno-1]+v.col_offset;b=offsets[v.end_lineno-1]+v.end_col_offset;out=raw[:a]+repr(FIXED['proposal']).encode()+raw[b:]
 before=copy.deepcopy(tree);after=ast.parse(out)
 for t in(before,after):
  for x in t.body:
   if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id=='PROPOSAL':x.value=ast.Constant(value='EXACT_PROPOSAL_SLOT')
 need(ast.dump(before,include_attributes=False)==ast.dump(after,include_attributes=False),'only adapter PROPOSAL value changed')
 return out
def literal_copy(raw,values):
 old=ast.parse(raw);offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[];hits={k:0 for k in values}
 for node in ast.walk(old):
  if isinstance(node,ast.Constant)and type(node.value)is str and node.value in values:
   replacement,count=values[node.value];hits[node.value]+=1;edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(replacement).encode()))
 need(len(values)==6 and hits=={k:1 for k in values}and all(v[1]==1 for v in values.values()),'exact six single literal retargets')
 out=raw
 for a,b,value in sorted(edits,reverse=True):out=out[:a]+value+out[b:]
 class Rewrite(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str and node.value in values:node.value=values[node.value][0]
   return node
 need(ast.dump(Rewrite().visit(copy.deepcopy(old)),include_attributes=False)==ast.dump(ast.parse(out),include_attributes=False),'all nonliteral issuer AST unchanged')
 def bodies(b):return {x.name:ast.get_source_segment(b.decode(),x)for x in ast.parse(b).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 need(bodies(raw)==bodies(out)and sorted(bodies(out))==['read','save'],'issuer helper bytes unchanged')
 return out
def _pending(m):
 adapter_raw=m.raw(FIXED['adapter']);clearance(m,FIXED['adapter_root'],FIXED['adapter_peer'],FIXED['adapter'])
 proposal=m.doc(FIXED['proposal']);paths=proposal['paths']['capture']
 need(paths['SELF']==CAPTURE+'/prepare.py'and paths['REQUEST']==REQUEST and paths['RUNNER_REVIEW']==REVIEW and paths['ATTEMPT']==E+'/persistent-string-promotion-boundary-preparation-v11'and paths['DEST']==E+'/persistent-string-promotion-boundary-bindings-v10'and paths['BINDING']==D+'/boundary-bindings.draft.json','exact fresh capture paths and unchanged destination')
 generation=m.doc(FIXED['generation'])
 need(generation['schema']=='promotion_v13_retry_capture_packet_root_source_generation_v1'and generation['actual_six_source_files_placed']is True,'exact retry six-source generation schema')
 need(all(generation[k]is False for k in (*FALSE,'runtime_admission','actual_prepare_or_capture_executed')),'source generation no runtime authority')
 wrapper_root=m.doc(generation['root_source_clearance']);clearance(m,generation['root_source_clearance'],wrapper_root['independent_source_review'],generation['source']);m.raw(generation['source'])
 files=generation['actual_placed_files'];need(type(files)is dict and files==generation['conservation']['files'],'actual six source joins')
 expected={CAPTURE+'/'+p for p in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{E+'/persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json'}
 need(set(files)==expected,'exact six source paths')
 lengths={}
 for p,ref in files.items():need(p==ref['path'],'source output key/path join');lengths[p]=len(m.raw(ref))
 gp=m.doc(generation['parameters']);need(gp==generation['conservation']['parameters'],'exact packet parameter join')
 for k in ('binding','selected_history','source_observation','binding_builder_root_review'):descriptor(gp[k])
 source=files[CAPTURE+'/prepare.py'];command_ref=files[CAPTURE+'/command-template.json'];request_ref=files[CAPTURE+'/root-request-template.json'];command=m.doc(command_ref);request=m.doc(request_ref)
 need(request['binding']==gp['binding']and request['issued_utc']is None and request['runner_root_source_review']=={'path':REVIEW,'sha256':None},'request binding and review/time remain pending')
 old_command=m.doc(FIXED['old_command']);wanted=copy.deepcopy(old_command);wanted['argv'][5:8]=[source['path'],source['sha256'],source['sha256']];wanted['root_request_path']=REQUEST
 need(command==wanted,'exact unchanged command loader and late request hash')
 adapted=replace_proposal(adapter_raw);scope={'__name__':'_pure_held_control_adapter'}
 exec(compile(adapted,'<held PROPOSAL-only control adapter>','exec',dont_inherit=True,optimize=0),scope)
 need(scope['PROPOSAL']==FIXED['proposal']and scope['COMMAND_BASELINES']['capture_issue']==FIXED['old_command']and scope['BASELINES']['capture_issue']==(FIXED['baseline']['path'],FIXED['baseline']['sha256']),'unchanged adapter roots except proposal')
 values=scope['replacements']('capture_issue',{'root_launch':LAUNCH},{},proposal['paths']);candidate=literal_copy(m.raw(FIXED['baseline']),values)
 old_issuer=m.raw(FIXED['old_issuer']);old_literals=[x.value for x in ast.walk(ast.parse(old_issuer))if isinstance(x,ast.Constant)];new_literals=[x.value for x in ast.walk(ast.parse(candidate))if isinstance(x,ast.Constant)]
 need(len(old_literals)==len(new_literals)and sum(a!=b for a,b in zip(old_literals,new_literals))==5,'five changes relative previous held issuer; six against reviewed baseline')
 runtime={p:ref['sha256']for p,ref in files.items()}
 for ref in (scope['MATERIALIZER'],scope['MATERIALIZER_ROOT']):runtime[ref['path']]=ref['sha256'];m.raw(ref)
 summary=generation['conservation']['acceptance_conservation']
 for key in ('summary_source','summary_policy'):
  ref=summary[key];descriptor(ref);runtime[ref['path']]=ref['sha256'];m.raw(ref)
 need(len(runtime)==10,'exact ten runtime source inputs')
 pending={'schema':'promotion_v13_held_control_parameters_v1','role':'capture_issue','paths':{'root_launch':LAUNCH},'descriptors':{'source':source,'root_source_review':{'path':REVIEW,'sha256':None},'root_request_template':request_ref,'command_template':command_ref},**FALSE}
 report={'schema':'promotion_v13_retry_issuer_pending_source_v1','candidate_sha256':digest(candidate),'candidate_bytes':len(candidate),'adapted_source_sha256':digest(adapted),'adapter_change':'PROPOSAL assignment only; all other bytes/AST unchanged','literal_changes':[{'old':k,'new':v,'count':count}for k,(v,count)in values.items()],'unchanged_definitions':['read','save'],'runtime_checked_files':dict(sorted(runtime.items())),'separate_required_runtime_data_inputs':{gp[k]['path']:gp[k]['sha256']for k in ('binding','selected_history')},'pending_control_parameters':pending,'six_source_lengths':lengths,'future_issuer_path':LAUNCH+'/issue-request.py','capture_root_clearance_pending':True,'issuer_imported_or_executed':False,'actual_request_issued':False,'actual_target_writes':False,'runtime_admission':False,**FALSE}
 return adapted,candidate,scope,report
def build_pending(metadata):
 m=Metadata(metadata);adapted,candidate,scope,report=_pending(m);report['checked_source_metadata']=dict(sorted(m.checked.items()));return {'adapter_source':adapted,'issuer_source':candidate},report
def resolve_review(parameters,metadata):
 need(type(parameters)is dict and set(parameters)=={'schema','capture_root','capture_peer',*FALSE}and parameters['schema']=='promotion_v13_retry_issuer_review_parameters_v1'and all(parameters[k]is False for k in FALSE),'closed actual review parameters')
 m=Metadata(metadata);adapted,candidate,scope,report=_pending(m);root_ref=parameters['capture_root'];peer_ref=parameters['capture_peer'];descriptor(root_ref);descriptor(peer_ref)
 future_dirs={LAUNCH,CAPTURE,E+'/persistent-string-promotion-boundary-preparation-v11',E+'/persistent-string-promotion-boundary-bindings-v10'}
 need(root_ref['path']==REVIEW and peer_ref['path']not in future_dirs|{REVIEW,REQUEST}and not any(peer_ref['path'].startswith(p+'/')for p in future_dirs)and peer_ref['path']not in report['runtime_checked_files']and peer_ref['path']not in report['separate_required_runtime_data_inputs'],'review paths separate from issuer/request/source outputs and declared data inputs')
 root=m.doc(root_ref);peer=m.doc(peer_ref)
 need(root['schema']=='persistent_string_promotion_boundary_preparation_root_source_review_v10'and peer['schema']=='promotion_v13_actual_retry_capture_packet_independent_source_review_v1','exact current root/peer review schemas')
 need(peer['source_generation']==FIXED['generation']and peer['source']==report['pending_control_parameters']['descriptors']['source']and peer['command_template']==report['pending_control_parameters']['descriptors']['command_template'],'exact retry peer generation/source/command joins')
 need(root['issuer']=='root'and root['independent_source_review']==peer_ref and root['source']==report['pending_control_parameters']['descriptors']['source'],'actual capture root/peer/source join')
 for value in(root,peer):need(value['source_review_passed']is True and value['blocking_findings']==[]and all(value[k]is False for k in FALSE),'actual source review no authority')
 need(root['checked_files']==peer['checked_files']==report['runtime_checked_files'],'exact ten current capture source pins')
 need(root['separate_required_runtime_data_inputs']==peer['separate_direct_authenticated_runtime_inputs']==report['separate_required_runtime_data_inputs'],'same separate binding/history direct inputs')
 resolved=copy.deepcopy(report['pending_control_parameters']);resolved['descriptors']['root_source_review']=copy.deepcopy(root_ref)
 actual,conservation=scope['build_control']('capture_issue',m.raw(FIXED['baseline']),resolved,metadata)
 need(actual==candidate and len(conservation['exact_literal_changes'])==6 and all(row['count']==1 for row in conservation['exact_literal_changes']),'resolved unchanged six-literal candidate')
 need(conservation['all_other_module_AST_unchanged']is True and conservation['raw_resource_terminal_request_and_acceptance_predicates_unchanged']is True and conservation['unchanged_definitions']==['read','save'],'full issuer checks conserved')
 return candidate,{'schema':'promotion_v13_retry_issuer_resolved_source_v1','candidate_sha256':digest(candidate),'candidate_bytes':len(candidate),'parameters':resolved,'capture_root_source_review':root_ref,'capture_independent_source_review':peer_ref,'conservation':conservation,'checked_source_metadata':dict(sorted(m.checked.items())),'mandatory_dispatch_review_sha256':root_ref['sha256'],'issuer_imported_or_executed':False,'actual_request_issued':False,'actual_target_writes':False,'runtime_admission':False,**FALSE}
