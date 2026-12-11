"""WriterV4 source generation only. No writer, prepare, scanner or payload execution."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
BASE=E/'persistent-string-promotion-gate-materialization-source-v3'
BASE_SHA='9847b8bd2c0b364cb9a1580fa7aa763074f0eec42aa5d985d1fbfb5863de7d92'
BASE_ROOT=C/'persistent-string-promotion-gate-materialization-root-source-review-v3.json'
BASE_ROOT_SHA='8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157'
CONTRACT=E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json'
CONTRACT_SHA='c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'
GUARD_TEMPLATE=E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json'
PATH_PARAMETERS={
 'SELF':str(H/'materialize.py'),
 'ATTEMPT':str(E/'persistent-string-promotion-gate-materialization-v7'),
 'REQUEST':str(C/'persistent-string-promotion-gate-materialization-root-request-v7.json'),
 'ROOT_REVIEW':str(C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json'),
 'CAPSULE':str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json'),
 'REPORT':str(E/'persistent-string-promotion-final-boundary-review-v7/independent-final-boundary-review.json'),
 'PREPARATION_ACCEPTANCE':str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'),
 'BOUNDARY_ACCEPTANCE':str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json'),
 'BOUNDARY_COLLECTION':str(E/'persistent-string-promotion-final-boundary-review-root-launch-v7/tool-terminal-collection.json'),
 'DEST':str(E/'persistent-string-promotion-boundary-bindings-v7'),
 'MATERIALIZER':str(E/'persistent-string-promotion-boundary-builder-source-v7/materialize_boundary.py'),
 'MATERIALIZER_REVIEW':str(C/'persistent-string-promotion-boundary-builder-root-source-review-v7.json'),
}
PARAMETER_NAMES=set(PATH_PARAMETERS)|{'MATERIALIZER_SHA','MATERIALIZER_REVIEW_SHA','MAX_FILES'}
BASE_TEMPLATES={'command-template.json':'3ac795447c10d793d7cc78cce2856b572f9ed08441202592a636174edc04019a','root-request-template.json':'d8bb7531395581960ea97b1a324726fbe2f8263c56c74b45ac696bc8cc58edd8','terminal-collection-contract.json':'1c19952e2ee1dd7a1d1e931bcbf02cfbc8cb35268a7e5e05b9d82fedd61f6572'}
def need(v,m):
 if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def sha(v,label):need(type(v)is str and re.fullmatch('[0-9a-f]{64}',v)is not None,label+' exact resolved SHA');return v
def descriptor(v,label):
 need(type(v)is dict and set(v)=={'path','sha256'},label+' descriptor fields');p=Path(v['path']);need(type(v['path'])is str and p.is_absolute()and str(p)==v['path']and '..'not in p.parts and p.is_relative_to(C),label+' canonical source/metadata path');sha(v['sha256'],label);return p,v['sha256']
def definitions(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(text):return {n.targets[0].id:n for n in ast.parse(text).body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def validate_parameters(p):
 need(type(p)is dict and set(p)==PARAMETER_NAMES,'exact15 writer parameters')
 for k,v in PATH_PARAMETERS.items():need(type(p[k])is str and p[k]==v,'fixed successor path '+k)
 for k in('MATERIALIZER_SHA','MATERIALIZER_REVIEW_SHA'):sha(p[k],k)
 need(type(p['MAX_FILES'])is int and p['MAX_FILES']==16384,'only approved primitive16384 count cap')
 return p
def render_source(baseline,parameters):
 """Pure15-assignment substitution plus one error-label literal; no source execution."""
 validate_parameters(parameters);need(type(baseline)is str and digest(baseline.encode())==BASE_SHA,'exact frozen writerV3')
 source=baseline;nodes=assignments(baseline);need(PARAMETER_NAMES<=set(nodes),'all substitution targets exist')
 for key in sorted(PARAMETER_NAMES):
  old=ast.get_source_segment(baseline,nodes[key]);need(source.count(old)==1,'unique assignment '+key)
  value='Path('+repr(parameters[key])+')'if key in PATH_PARAMETERS else repr(parameters[key]);source=source.replace(old,key+'='+value,1)
 need(source.count("'finite8192 input map'")==1,'unique existing preflight error label');source=source.replace("'finite8192 input map'","'finite16384 input map'",1)
 olddefs,newdefs=definitions(baseline),definitions(source);need(set(olddefs)==set(newdefs)and len(olddefs)==32,'same32 definitions')
 need(newdefs['preflight']==olddefs['preflight'].replace("'finite8192 input map'","'finite16384 input map'",1),'preflight only count label differs')
 need(all(newdefs[k]==v for k,v in olddefs.items()if k!='preflight'),'other31 definitions byte identical')
 def stripped(text):return ast.Module(body=[n for n in ast.parse(text).body if not(isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id in PARAMETER_NAMES)],type_ignores=[])
 normalized=source.replace("'finite16384 input map'","'finite8192 input map'",1);need(ast.dump(stripped(baseline))==ast.dump(stripped(normalized)),'other module AST unchanged')
 need("0<len(pins)<=MAX_FILES-2"in newdefs['derive_final_map']and'0<len(pins)<=MAX_FILES'in newdefs['preflight'],'unchanged two-slot reserve and final-map cap')
 return source
def render_templates(source,command,request,terminal,guard_raw,guard_sha):
 """Inert template derivation; no future actual or writer-root review hashes."""
 sha(guard_sha,'V12 guard template');need(type(guard_raw)is bytes and digest(guard_raw)==guard_sha,'exact supplied V12 guard template bytes')
 source_ref={'path':PATH_PARAMETERS['SELF'],'sha256':digest(source.encode())};command=copy.deepcopy(command);argv=command['argv']
 need(len(argv)==9 and argv[-1]is None and argv[6]==argv[7]==BASE_SHA,'exact baseline loader/source handoff')
 argv[5]=source_ref['path'];argv[6]=argv[7]=source_ref['sha256'];command['root_request_path']=PATH_PARAMETERS['REQUEST'];need([i for i,v in enumerate(argv)if v is None]==[8],'only root-request SHA unresolved')
 request=copy.deepcopy(request);request['source']=source_ref
 terminal=copy.deepcopy(terminal);terminal['collection_path']=str(E/'persistent-string-promotion-gate-materialization-root-launch-v7/tool-terminal-collection.json');terminal['outcome_path']=str(E/'persistent-string-promotion-gate-materialization-v7/outcome.json')
 need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and len(terminal['collection_fields'])==11,'full timed11 terminal protocol unchanged')
 guard=json.loads(guard_raw);need(guard['argv'][:5]==argv[:5]and len(guard['argv'])==9 and guard['argv'][7]==str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')and guard['argv'][8]is None,'V12 guard exact loader and unused V7 gate path')
 return {'command-template.json':command,'root-request-template.json':request,'terminal-collection-contract.json':terminal},source_ref
def validate_acceptance_contract(baseline,contract):
 nodes=assignments(baseline);fields=ast.literal_eval(nodes['PREPARATION_ACCEPTANCE_FIELDS'].value).split()
 need(set(contract['exact_fields'])==set(fields)and len(fields)==24,'unchanged exact24 preparation acceptance fields')
 need(contract['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and contract['future_record_path']==PATH_PARAMETERS['PREPARATION_ACCEPTANCE'],'V9 contract and unchanged writer acceptance schema')
 need(contract['preparation_result_path']==str(Path(PATH_PARAMETERS['DEST'])/'preparation-result.json')and contract['history_path']==str(Path(PATH_PARAMETERS['DEST'])/'post-disposition-history.json'),'contract exact prepared generation7')
 for k in('execution_authorization','proof_acceptance','full_port_complete','actual_record_issued','actual_preparation_accepted_by_this_contract'):need(contract[k]is False,'inert acceptance contract '+k)
 return True
def build(config_path):
 """Authenticate only completed static inputs; emit source/templates exclusively."""
 checked={}
 def read(path,expected=None):
  path=Path(path);need(path.is_relative_to(C)and path.suffix in('.json','.py','.md'),'source/metadata-only generator read');b=path.read_bytes();h=digest(b);need(expected is None or h==expected,'source/metadata changed '+str(path));checked[str(path)]=h;return b
 def doc(path,h=None):return json.loads(read(path,h))
 config=doc(config_path);need(config['schema']=='promotion_gate_writer_v4_source_parameters_v1','writerV4 config schema')
 for k in('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','actual_writer_source_generated'):need(config[k]is False,'inert config '+k)
 p=validate_parameters(config['writer_parameters']);need(config['guard_command_template']['path']==str(GUARD_TEMPLATE),'fixed V12 guard template path');gp,gh=descriptor(config['guard_command_template'],'guard template')
 # Refuse unresolved mandatory parameters before loading any source component.
 baseline=read(BASE/'materialize.py',BASE_SHA).decode();oldroot=doc(BASE_ROOT,BASE_ROOT_SHA);need(oldroot['source_review_passed']is True and oldroot['checked_files'].get(str(BASE/'materialize.py'))==BASE_SHA,'frozen V3 root approval')
 materializer=read(p['MATERIALIZER'],p['MATERIALIZER_SHA']);root=doc(p['MATERIALIZER_REVIEW'],p['MATERIALIZER_REVIEW_SHA'])
 need(root['schema']=='persistent_string_promotion_boundary_builder_root_source_review_v7'and root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[],'final MAT7 root source review')
 need(root['source']=={'path':p['MATERIALIZER'],'sha256':p['MATERIALIZER_SHA']}and root['checked_files'].get(p['MATERIALIZER'])==p['MATERIALIZER_SHA'],'root binds exact finalized MAT7')
 for k in('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(root[k]is False,'MAT7 root source-only '+k)
 peer_ref=root['independent_source_review'];need(peer_ref['path']==str(C/'persistent-string-promotion-boundary-builder-independent-source-review-v7.json'),'fixed MAT7 independent source review');peer=doc(*descriptor(peer_ref,'MAT7 peer'))
 need(peer['source_review_passed']is True and peer['blocking_findings']==[]and peer['checked_files'].get(p['MATERIALIZER'])==p['MATERIALIZER_SHA'],'independent MAT7 source binds same bytes')
 sources=ast.literal_eval(assignments(materializer.decode())['SOURCES'].value)
 for key in('plan','guard','outer','helper','source_migration','source_root','source_peer'):
  value=sources[key];need(type(value)in(tuple,list)and len(value)==2,'MAT7 source descriptor '+key);sha(value[1],key);read(value[0],value[1])
 v12root=doc(*sources['source_root']);v12peer=doc(*sources['source_peer'])
 need(v12root['schema']=='persistent_string_promotion_recovery_root_source_review_v12'and v12root['issuer']=='root'and v12root['source_review_passed']is True and v12root['blocking_findings']==[]and v12peer['source_review_passed']is True and v12peer['blocking_findings']==[],'completed V12 source clearances from MAT7')
 guard_raw=read(gp,gh);guard=json.loads(guard_raw);need(guard['argv'][5:7]==list(sources['guard'])and v12root['checked_files'].get(str(gp))==gh,'exact V12 root-reviewed guard dispatch template')
 contract=doc(CONTRACT,CONTRACT_SHA);validate_acceptance_contract(baseline,contract)
 source=render_source(baseline,p);templates,source_ref=render_templates(source,*(doc(BASE/name,h)for name,h in BASE_TEMPLATES.items()),guard_raw,gh)
 # Future driver pins are deliberately not prerequisites: its later source
 # clearance incorporates this writer. Runtime attestations are checked by main.
 targets=[H/'materialize.py',*(H/name for name in templates),H/'guard-command-template.json',H/'source-generation.json'];need(all(not path.exists()for path in targets),'all generated source outputs fresh')
 read(Path(__file__))
 record={'schema':'promotion_gate_writer_v4_generated_source_v1','baseline':{'path':str(BASE/'materialize.py'),'sha256':BASE_SHA},'source':source_ref,'source_parameters':p,'checked_source_files':checked,'changed_assignments':sorted(PARAMETER_NAMES),'changed_functions':['preflight'],'preflight_change':'error-label literal only: finite8192→finite16384','other31_definitions_byte_identical':True,'other_module_AST_identical':True,'count_cap':16384,'capsule_reserved_slots':2,'max_leaf_bytes':256*2**20,'max_total_bytes':2*2**30,'guard_command_template':{'path':str(H/'guard-command-template.json'),'sha256':gh},'preparation_acceptance_contract':{'path':str(CONTRACT),'sha256':CONTRACT_SHA},'future_driver_source_context':config['future_driver_source_context'],'future_driver_source_clearance_claimed':False,'future_runtime_hashes_embedded':False,'actual_prepare_materialize_capture_scan_gate_job_performed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'materialize.py').open('x')as f:f.write(source)
 for name,value in {**templates,'source-generation.json':record}.items():
  with(H/name).open('x')as f:json.dump(value,f,indent=2,sort_keys=True);f.write('\n')
 with(H/'guard-command-template.json').open('xb')as f:f.write(guard_raw)
 return source_ref
if __name__=='__main__':
 need(len(sys.argv)==2,'resolved source-parameter file required');print(json.dumps({'source':build(sys.argv[1]),'actual_gate_issued':False,'full_port_complete':False},sort_keys=True))
