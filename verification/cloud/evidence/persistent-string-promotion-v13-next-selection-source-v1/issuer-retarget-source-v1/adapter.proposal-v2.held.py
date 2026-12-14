"""Pure held transforms for three root controls; no filesystem or runtime calls."""
import ast
import copy
import hashlib
import json
import math
import re
from pathlib import PurePosixPath
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
PROPOSAL={'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-root-path-proposal-v2/paths.json', 'sha256': '55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'}
BASELINES={
 'capture_issue':(E+'/persistent-string-promotion-boundary-preparation-root-launch-v9/issue-request.py','5bc926feb64d76445a38d0082517018ef13667e0954d19d78ef9580e2f17be34'),
 'writer_issue':(E+'/persistent-string-promotion-gate-materialization-root-launch-v8/issue-request.py','b01901d4e6791041e1fea723b04e97f1707d3cad026f66358b2c5e2654af036e'),
 'post_request':(E+'/persistent-string-promotion-gate-materialization-root-launch-v8/build-post-request.py','4c382f468db688b771f8a9943fb73efa71143b5874d1db255f4f69a1ef5871ee')}
COMMAND_BASELINES={
 'capture_issue':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/command-template.json','sha256':'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2'},
 'writer_issue':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/command-template.json','sha256':'a47def7a08b10eb47190ac637f60916e5ebc1d3d1deda1d2136346eee5ce29ec'},
 'post_request':{'path':E+'/persistent-string-promotion-gate-materialization-root-launch-v8/post-command-template.json','sha256':'6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178'}}
WRITER_REQUEST_BASELINE={'path':E+'/persistent-string-promotion-gate-materialization-source-v5/root-request-template.json','sha256':'11e87f5465cb16ad6617019a26434d5f0c74674bce20b9418bd8f76b4fdede45'}
MATERIALIZER={'path':E+'/persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','sha256':'5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'}
MATERIALIZER_ROOT={'path':C+'/persistent-string-promotion-boundary-builder-root-source-review-v8.json','sha256':'aba1a9306377b4ca93ca66ad98700e3af75688d872bf1d4377a90688fd625188'}
DESCRIPTORS={
 'capture_issue':{'source','root_source_review','root_request_template','command_template'},
 'writer_issue':{'source','root_source_review','root_request_template','command_template','preparation_acceptance'},
 'post_request':{'source','root_source_review','command_template'}}
PATHS={'capture_issue':{'root_launch'},'writer_issue':{'root_launch'},'post_request':{'root_launch','root_post_review'}}
def need(value,message):
 if not value:raise ValueError(message)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def path(value):
 need(type(value)is str and value.startswith(C+'/')and str(PurePosixPath(value))==value and all(x not in ('','.','..','.env')and not x.endswith('.env')for x in value[1:].split('/'))and '\\'not in value and '\x00'not in value,'canonical explicit source/control path')
 return value
def descriptor(value):
 need(type(value)is dict and set(value)=={'path','sha256'},'closed descriptor')
 path(value['path']);need(type(value['sha256'])is str and re.fullmatch('[0-9a-f]{64}',value['sha256'])is not None,'complete descriptor digest');return value
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],v)for k,v in b.items())
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def strict(raw):
 def pairs(rows):
  out={}
  for k,v in rows:need(k not in out,'unique JSON keys');out[k]=v
  return out
 def floating(text):
  value=float(text);need(math.isfinite(value),'finite JSON float');return value
 def invalid(text):raise ValueError('nonfinite JSON constant')
 return json.loads(raw,object_pairs_hook=pairs,parse_float=floating,parse_constant=invalid)
def validate(role,value,metadata):
 need(role in BASELINES and type(value)is dict and set(value)=={'schema','role','paths','descriptors',*FALSE},'closed held control parameters')
 need(value['schema']=='promotion_v13_held_control_parameters_v1'and value['role']==role and all(value[k]is False for k in FALSE),'held parameter schema/role/no authority')
 paths=value['paths'];refs=value['descriptors']
 need(type(paths)is dict and set(paths)==PATHS[role]and type(refs)is dict and set(refs)==DESCRIPTORS[role],'closed role slots')
 for p in paths.values():path(p)
 need(paths['root_launch'].startswith(E+'/')and PurePosixPath(paths['root_launch']).suffix=='','explicit evidence root launch source directory')
 need(type(metadata)is dict and all(type(k)is str and type(v)is bytes and len(v)<=16*2**20 for k,v in metadata.items())and sum(map(len,metadata.values()))<=128*2**20,'bounded immutable source metadata only')
 observed={}
 def raw(ref):
  descriptor(ref);b=metadata.get(ref['path']);need(type(b)is bytes and digest(b)==ref['sha256'],'exact source metadata '+ref['path'])
  need(ref['path']not in observed or observed[ref['path']]==ref['sha256'],'no source descriptor conflict');observed[ref['path']]=ref['sha256'];return b
 def doc(ref):return strict(raw(ref))
 proposal=doc(PROPOSAL);roles=proposal['paths'];p=roles['capture'if role=='capture_issue'else'writer']
 for ref in refs.values():raw(ref)
 source=refs['source'];review=doc(refs['root_source_review']);command=doc(refs['command_template'])
 source_path=p['SELF']if role!='post_request'else paths['root_launch']+'/review-writer.py'
 review_path=p['RUNNER_REVIEW']if role=='capture_issue'else p['ROOT_REVIEW']if role=='writer_issue'else paths['root_post_review']
 command_path=str(PurePosixPath(source_path).parent)+('/post-command-template.json'if role=='post_request'else'/command-template.json')
 need(source['path']==source_path and refs['root_source_review']['path']==review_path and refs['command_template']['path']==command_path,'exact role source/review/template paths')
 need(review['source_review_passed']is True and review['blocking_findings']==[]and review.get('issuer')=='root'and all(review[k]is False for k in ('proof_acceptance','full_port_complete'))and review.get('execution_authorization',False)is False,'root source clearance without execution authority')
 for ref in (source,refs['command_template']):need(review['checked_files'].get(ref['path'])==ref['sha256'],'root source clearance exact source/template')
 old_command=doc(COMMAND_BASELINES[role]);expected=copy.deepcopy(old_command)
 expected['argv'][5:8]=[source['path'],source['sha256'],source['sha256']]
 if role!='post_request':expected['root_request_path']=p['REQUEST']
 need(same(command,expected),'unchanged loader/interpreter/cwd/late arguments and inert command fields')
 if role=='capture_issue':
  request=doc(refs['root_request_template'])
  need(refs['root_request_template']['path']==str(PurePosixPath(source_path).parent)+'/root-request-template.json','exact capture request template')
  need(review['checked_files'].get(refs['root_request_template']['path'])==refs['root_request_template']['sha256']and review['command_template']==refs['command_template'],'root checks exact capture request and command relation')
  need(type(request)is dict and set(request)=={'schema','issuer','issued_utc','source','runner_root_source_review','binding','materializer','materializer_root_source_review','proof_acceptance','full_port_complete'},'same10 capture request fields')
  need(request['schema']=='persistent_string_promotion_boundary_preparation_root_disposition_v1'and request['issuer']=='root'and request['issued_utc']is None,'unissued capture template')
  need(request['source']==source and request['runner_root_source_review']=={'path':review_path,'sha256':None},'exact source and pending root review')
  descriptor(request['binding']);need(request['binding']['path']==p['BINDING'],'exact later concrete binding path')
  need(request['materializer']==MATERIALIZER and request['materializer_root_source_review']==MATERIALIZER_ROOT,'final exact MAT8 source/root')
  need(request['proof_acceptance']is request['full_port_complete']is False,'no capture proof authority')
 elif role=='writer_issue':
  request=doc(refs['root_request_template']);expected_request=doc(WRITER_REQUEST_BASELINE);expected_request['source']=source
  need(refs['root_request_template']['path']==str(PurePosixPath(source_path).parent)+'/root-request-template.json'and same(request,expected_request),'same15 unissued writer template fields and only source changes')
  need(review['checked_files'].get(refs['root_request_template']['path'])==refs['root_request_template']['sha256'],'root checks exact writer request')
  accepted=doc(refs['preparation_acceptance'])
  need(refs['preparation_acceptance']['path']==p['PREPARATION_ACCEPTANCE']and accepted['schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and accepted['issuer']=='root'and accepted['actual_full_preparation_accepted']is True and accepted['proof_acceptance']is accepted['full_port_complete']is False,'exact already issued preparation acceptance required for future writer source binding')
 return paths,refs,roles,observed

def replacements(role,paths,refs,roles):
 p=roles['capture'if role=='capture_issue'else'writer'];relative=lambda value,base:str(PurePosixPath(value).relative_to(base))
 if role=='capture_issue':
  return {
   'persistent-string-promotion-boundary-preparation-source-v8':(relative(str(PurePosixPath(p['SELF']).parent),E),1),
   'persistent-string-promotion-boundary-preparation-root-launch-v9':(relative(paths['root_launch'],E),1),
   'persistent-string-promotion-boundary-preparation-root-source-review-v8.json':(relative(p['RUNNER_REVIEW'],C),1),
   'persistent-string-promotion-boundary-preparation-root-disposition-v9.json':(relative(p['REQUEST'],C),1),
   'persistent-string-promotion-boundary-preparation-v9':(relative(p['ATTEMPT'],E),1),
   'persistent-string-promotion-boundary-bindings-v7':(relative(p['DEST'],E),1)}
 if role=='writer_issue':
  return {
   'persistent-string-promotion-gate-materialization-source-v5':(relative(str(PurePosixPath(p['SELF']).parent),E),1),
   'persistent-string-promotion-gate-materialization-root-launch-v8':(relative(paths['root_launch'],E),1),
   'persistent-string-promotion-gate-materialization-root-source-review-v5.json':(relative(p['ROOT_REVIEW'],C),1),
   'persistent-string-promotion-final-boundary-review-root-capsule-v8.json':(relative(p['CAPSULE'],C),1),
   'persistent-string-promotion-final-boundary-review-v8/independent-final-boundary-review.json':(relative(p['REPORT'],E),1),
   'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json':(relative(p['PREPARATION_ACCEPTANCE'],C),1),
   'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json':(relative(p['BOUNDARY_ACCEPTANCE'],C),1),
   'persistent-string-promotion-gate-materialization-v8':(relative(p['ATTEMPT'],E),1),
   'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json':(relative(p['DEST']+'/root-one-shot-gate.json',E),1),
   'persistent-string-promotion-gate-materialization-root-request-v8.json':(relative(p['REQUEST'],C),2),
   '11e87f5465cb16ad6617019a26434d5f0c74674bce20b9418bd8f76b4fdede45':(refs['root_request_template']['sha256'],1),
   'a47def7a08b10eb47190ac637f60916e5ebc1d3d1deda1d2136346eee5ce29ec':(refs['command_template']['sha256'],1),
   '767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e':(refs['root_source_review']['sha256'],1),
   'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1':(refs['preparation_acceptance']['sha256'],1)}
 return {
  'persistent-string-promotion-gate-materialization-root-launch-v8':(relative(paths['root_launch'],E),1),
  'persistent-string-promotion-gate-materialization-root-post-root-source-review-v8.json':(relative(paths['root_post_review'],C),1),
  E+'/persistent-string-promotion-gate-materialization-root-launch-v8/review-writer.py':(refs['source']['path'],1),
  E+'/persistent-string-promotion-gate-materialization-root-launch-v8/post-command-template.json':(refs['command_template']['path'],1),
  '33b6796d7771e5747cf3486bcc0d6de2deeac353d5d5525d1027e03c2b506cde':(refs['source']['sha256'],1),
  '6193ac29c3abfe9eb8fd57f1e614d993a2d8ce0d171bddc77b7bcde46d0f9178':(refs['command_template']['sha256'],2),
  'persistent-string-promotion-gate-materialization-root-request-v8.json':(relative(p['REQUEST'],C),1)}

def build_control(role,baseline,parameters,metadata):
 need(type(baseline)is bytes and digest(baseline)==BASELINES.get(role,(None,None))[1],'exact frozen control baseline')
 paths,refs,roles,observed=validate(role,parameters,metadata);values=replacements(role,paths,refs,roles)
 old=baseline.decode();tree=ast.parse(old);offsets=[0]
 for line in baseline.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[];hits={k:0 for k in values}
 for node in ast.walk(tree):
  if isinstance(node,ast.Constant)and type(node.value)is str and node.value in values:
   hits[node.value]+=1;replacement,_=values[node.value]
   edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(replacement).encode()))
 need(hits=={k:n for k,(_,n)in values.items()},'exact closed baseline literal census')
 new=baseline
 for a,b,replacement in sorted(edits,reverse=True):new=new[:a]+replacement+new[b:]
 result=ast.parse(new)
 class Transform(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str and node.value in values:node.value=values[node.value][0]
   return node
 need(ast.dump(Transform().visit(copy.deepcopy(tree)),include_attributes=False)==ast.dump(result,include_attributes=False),'all remaining module AST unchanged')
 def definitions(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 need(definitions(old)==definitions(new.decode()),'all existing helper definition bytes unchanged')
 report={'schema':'promotion_v13_held_control_conservation_v1','role':role,'baseline':{'path':BASELINES[role][0],'sha256':BASELINES[role][1]},'candidate_sha256':digest(new),'exact_literal_changes':[{'old':k,'new':v,'count':n}for k,(v,n)in values.items()],'unchanged_definitions':sorted(definitions(old)),'all_other_module_AST_unchanged':True,'raw_resource_terminal_request_and_acceptance_predicates_unchanged':True,'source_metadata':dict(sorted(observed.items())),'operational_source_placement_performed':False,'actual_control_invoked':False,'actual_acceptance_created':False,**FALSE}
 return new,report
