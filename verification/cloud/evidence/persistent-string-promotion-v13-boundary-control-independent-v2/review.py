"""Independent source-only review of held boundary controls and new closure helpers."""
import ast,copy,hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';P='persistent-string-promotion-'
A=E/(P+'v13-control-adapter-source-v1/capsule-source-v1');O=Path(__file__).parent
checked={};checks=[]
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path,sha=None):
 p=Path(path);check('finite source path '+p.name,p.is_relative_to(C)and not p.is_symlink());b=p.read_bytes()
 check('bounded source metadata '+p.name,len(b)<=16*2**20);h=digest(b);check('source SHA '+p.name,sha is None or sha==h)
 check('source conflict '+p.name,str(p)not in checked or checked[str(p)]==h);checked[str(p)]=h;return b
def doc(path,sha=None):return json.loads(read(path,sha))
def enc(value):return(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def refuse(label,call):
 try:call()
 except(ValueError,KeyError,TypeError,AssertionError):checks.append(label);return
 raise AssertionError('unexpected acceptance '+label)
manifest=doc(A/'manifest-v3.json','3b22689eb232c48ac1f83beff419d7721ffa75b1fcb33fcada48fa6994b042ac')
freeze=doc(A/'freeze-v3.json','cde6ec4f13afb4023e8b008f2c1615e75724bcbd1dbd26081f0ba9738e260fd9')
check('56 fixed author pins',len(manifest['files'])==56)
for path,sha in manifest['files'].items():read(path,sha)
check('author manifest freeze join',freeze['manifest']=={'path':str(A/'manifest-v3.json'),'sha256':checked[str(A/'manifest-v3.json')]})
builder=read(A/'build.draft05.py','fee660bebbf710a594b8650db494cb28072c1f8f764fd0f8f2870b523652a1ec')
fragment=read(A/'extra_closure.py','630284c3a7ca1e36d85963df747027577eebf8e579f4c4fa8572337590c0c74e')
ns={'__name__':'_independent_boundary_controls'}
exec(compile(builder,str(A/'build.draft05.py'),'exec',dont_inherit=True,optimize=0),ns)
for tree,name in [(ast.parse(builder),'builder'),(ast.parse(fragment),'fragment')]:
 check(name+' inert module top level',all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str)for n in tree.body))
check('builder no physical read or operational calls',all(not(isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr in {'read_bytes','read_text','open','stat','lstat','create_owner','make_provider','system','run','Popen'})and not(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in {'open','exec','eval'})for n in ast.walk(ast.parse(builder))))
proposal_raw=read(ns['PROPOSAL']['path'],ns['PROPOSAL']['sha256']);proposal=json.loads(proposal_raw)['paths']
baselines={role:read(ref['path'],ref['sha256'])for role,ref in ns['BASELINES'].items()}
oldH=E/(P+'final-boundary-review-source-v6')
capsule_raw=read(oldH/'capsule-template.json','5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e')
command_raw=read(ns['BASELINE_TEMPLATES']['command']['path'],ns['BASELINE_TEMPLATES']['command']['sha256'])
terminal_raw=read(ns['BASELINE_TEMPLATES']['terminal']['path'],ns['BASELINE_TEMPLATES']['terminal']['sha256'])
collector_raw=read(E/(P+'final-absence-source-v7/terminal-collection-contract.json'),'677205d92f46b93c5b2c200f346e1841beade07a77cada35e6fcf1591c438a71')
collector=json.loads(collector_raw);scan_out=str(Path(collector['outcome_path']).parent)
paths={'source_directory':proposal['boundary']['HERE'],'root_launch_directory':str(PurePosixPath(proposal['writer']['BOUNDARY_COLLECTION']).parent),'binding':proposal['capture']['BINDING'],'preparation_result':proposal['capture']['DEST']+'/preparation-result.json','capture_actual_acceptance':proposal['boundary']['ROOT_PREPARATION_ACCEPTANCE'],'absence_actual_acceptance':str(O/'FICTIONAL_SOURCE_ONLY/absence-acceptance.json'),'boundary_source_root_review':proposal['boundary']['ROOT_REVIEW'],'capture_source_root_review':proposal['capture']['RUNNER_REVIEW'],'absence_source_root_review':str(C/(P+'final-absence-root-source-review-v7.json')),'writer_source_root_review':proposal['writer']['ROOT_REVIEW'],'preparation_root_launch_directory':str(O/'FICTIONAL_SOURCE_ONLY/capture-launch'),'absence_root_launch_directory':str(Path(collector['collection_path']).parent),'capsule':proposal['boundary']['CAPSULE'],'boundary_output':proposal['boundary']['OUT'],'writer_output':proposal['writer']['ATTEMPT'],'writer_request':proposal['writer']['REQUEST'],'boundary_acceptance':proposal['writer']['BOUNDARY_ACCEPTANCE'],'gate':proposal['boundary']['GATE']}
metadata={ns['PROPOSAL']['path']:proposal_raw,str(oldH/'command-template.json'):command_raw,str(oldH/'terminal-collection-contract.json'):terminal_raw,str(oldH/'capsule-template.json'):capsule_raw,ns['COLLECTOR_CONTRACT']['path']:collector_raw}
def put(path,value):
 raw=value if type(value)is bytes else enc(value);metadata[path]=raw;return {'path':path,'sha256':digest(raw)}
first=str(O/'FICTIONAL_SOURCE_ONLY/original1.v');second=str(O/'FICTIONAL_SOURCE_ONLY/original2.v')
original={first:'1'*64,second:'2'*64}
binding={'schema':'persistent_string_promotion_v8_boundary_bindings_v1','input_refs':original,'proof_acceptance':False,'full_port_complete':False}
refs={'binding':put(paths['binding'],binding)}
history={'path':proposal['capture']['DEST']+'/post-disposition-history.json','sha256':'3'*64}
prepared={'schema':'persistent_string_promotion_v13_boundary_preparation_v1','history_ref':history,'complete_input_refs':{**original,history['path']:history['sha256']},'proof_acceptance':False,'full_port_complete':False}
refs['preparation_result']=put(paths['preparation_result'],prepared)
boundary_source={'path':paths['source_directory']+'/review.py','sha256':'4'*64}
for key in ('capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 refs[key]=put(paths[key],{'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{boundary_source['path']:boundary_source['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'fixture':'fictional source-only record'})
capture_collection={'path':paths['preparation_root_launch_directory']+'/tool-terminal-collection.json','sha256':'5'*64}
scan_collection={'path':collector['collection_path'],'sha256':'6'*64}
absence={'path':scan_out+'/root-one-shot-absence.json','sha256':'7'*64}
cap_checked={refs['preparation_result']['path']:refs['preparation_result']['sha256'],capture_collection['path']:capture_collection['sha256'],proposal['capture']['ATTEMPT']+'/outcome.json':'8'*64}
scan_checked={scan_collection['path']:scan_collection['sha256'],absence['path']:absence['sha256'],collector['root_activation_path']:'9'*64,collector['outcome_path']:'a'*64,scan_out+'/raw-scan.json':'b'*64}
refs['capture_actual_acceptance']=put(paths['capture_actual_acceptance'],{'schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','issuer':'root','actual_full_preparation_accepted':True,'preparation_result':refs['preparation_result'],'tool_terminal_collection':capture_collection,'checked_files':cap_checked,'proof_acceptance':False,'full_port_complete':False,'fixture':'fictional source-only record'})
refs['absence_actual_acceptance']=put(paths['absence_actual_acceptance'],{'schema':'persistent_string_promotion_final_absence_root_actual_terminal_review_v1','issuer':'root','full_actual_collection_verified':True,'tool_terminal_collection':scan_collection,'final_absence':absence,'checked_files':scan_checked,'proof_acceptance':False,'full_port_complete':False,'fixture':'fictional source-only record'})
late_paths={'root_source_review':paths['boundary_source_root_review'],'original_preparation':paths['preparation_result'],'preparation_collection':capture_collection['path'],'preparation_outcome':proposal['capture']['ATTEMPT']+'/outcome.json','scan_activation':collector['root_activation_path'],'scan_collection':collector['collection_path'],'scan_outcome':collector['outcome_path'],'scan_raw':scan_out+'/raw-scan.json','final_absence':absence['path']}
capsule=json.loads(capsule_raw);capsule['source']=boundary_source;capsule['original_binding']=refs['binding']
for key,path in late_paths.items():capsule[key]={'path':path,'sha256':None}
refs['capsule_template']=put(paths['source_directory']+'/capsule-template.json',capsule)
command=json.loads(command_raw);command['argv'][5:8]=[boundary_source['path'],boundary_source['sha256'],boundary_source['sha256']];command['capsule_path']=paths['capsule']
refs['command_template']=put(paths['source_directory']+'/command-template.json',command)
terminal=json.loads(terminal_raw);terminal['collection_path']=paths['root_launch_directory']+'/tool-terminal-collection.json';terminal['outcome_path']=paths['boundary_output']+'/outcome.json'
refs['terminal_contract']=put(paths['source_directory']+'/terminal-collection-contract.json',terminal)
# The template is frozen BEFORE its root review. Its own root-review hash stays
# None while the review authenticates all three templates; no hash cycle exists.
root_checked={boundary_source['path']:boundary_source['sha256'],**{refs[key]['path']:refs[key]['sha256']for key in ('capsule_template','command_template','terminal_contract')}}
refs['boundary_source_root_review']=put(paths['boundary_source_root_review'],{'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':root_checked,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'fixture':'fictional source-only record'})
check('actual predecessor exact2fixed9NULL pattern',{k for k,v in json.loads(capsule_raw).items()if type(v)is dict and v.get('sha256','absent')is None}==set(late_paths))
check('candidate preserves exact9NULL hashes',{k for k,v in capsule.items()if type(v)is dict and v.get('sha256','absent')is None}==set(late_paths))
check('acyclic template hash then root review hash',json.loads(metadata[refs['boundary_source_root_review']['path']])['checked_files'][refs['capsule_template']['path']]==refs['capsule_template']['sha256']and json.loads(metadata[refs['capsule_template']['path']])['root_source_review']['sha256']is None)
direct=put(str(O/'FICTIONAL_SOURCE_ONLY/control.py'),b'# fictional retained control bytes\n')
extra_leaf=str(O/'FICTIONAL_SOURCE_ONLY/map-leaf.py')
extra_review={'source_review_passed':True,'blocking_findings':[],'checked_files':{extra_leaf:'8'*64},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,'nested_ignored':{'path':str(O/'FICTIONAL_SOURCE_ONLY/unfollowed.py'),'sha256':'9'*64}}
extra_ref=put(str(O/'FICTIONAL_SOURCE_ONLY/extra-review.json'),extra_review)
authority={'role':'explicit_review','descriptor':extra_ref,'field':'checked_files','required_pass_field':'source_review_passed','declared_count':1}
params={'schema':'promotion_v13_boundary_control_parameters_v1','paths':paths,'descriptors':refs,'extra_control_refs':[direct],'extra_review_maps':[authority],'expected_u_files':24,'expected_u_bytes':123456,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
# Independently enumerate permitted old paths and hashes for complete AST comparison.
path_slots=[
 ('final-boundary-review-source-v6','source_directory',E),('final-boundary-review-root-launch-v8','root_launch_directory',E),
 ('boundary-selection-v9-draft/boundary-bindings.draft.json','binding',E),('boundary-bindings-v7/preparation-result.json','preparation_result',E),
 ('boundary-preparation-root-actual-acceptance-v7.json','capture_actual_acceptance',C),('final-absence-root-actual-terminal-review-v4.json','absence_actual_acceptance',C),
 ('final-boundary-review-root-source-review-v6.json','boundary_source_root_review',C),('boundary-preparation-root-source-review-v8.json','capture_source_root_review',C),
 ('final-absence-root-source-review-v6.json','absence_source_root_review',C),('gate-materialization-root-source-review-v5.json','writer_source_root_review',C),
 ('boundary-preparation-root-launch-v9','preparation_root_launch_directory',E),('final-absence-root-launch-v7','absence_root_launch_directory',E),
 ('final-boundary-review-root-capsule-v8.json','capsule',C),('final-boundary-review-v8','boundary_output',E),
 ('gate-materialization-v8','writer_output',E),('gate-materialization-root-request-v8.json','writer_request',C),
 ('final-boundary-review-root-actual-acceptance-v8.json','boundary_acceptance',C),('boundary-bindings-v7/root-one-shot-gate.json','gate',E)]
old_hashes={'binding':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448','preparation_result':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09','capture_actual_acceptance':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1','absence_actual_acceptance':'8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702','boundary_source_root_review':'19c052d555a6617d8b565967bdf58e545af48aaf94923d546122c4c433da2274','capture_source_root_review':'0027b415ac4bdb6e5ae9067019616e281df4fc5e51118fd730590f96b5eb81b3','absence_source_root_review':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a','writer_source_root_review':'767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e','capsule_template':'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e','command_template':'f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b','terminal_contract':'da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f'}
helper_names={'explicit_descriptor','explicit_review_json','include_explicit_controls','validate_expanded_closure'}
constant_values={'EXPLICIT_CONTROL_REFS':params['extra_control_refs'],'EXPLICIT_REVIEW_MAPS':params['extra_review_maps'],'EXPLICIT_FORBIDDEN':sorted(paths[k]for k in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory')),'EXPECTED_U_FILES':24,'EXPECTED_U_BYTES':123456}
role_results={}
for role,baseline in baselines.items():
 candidate,conservation=ns['transform'](role,baseline,params,metadata,fragment)
 oldtree=ast.parse(baseline);newtree=ast.parse(candidate);mapping={P+old:str(Path(paths[key]).relative_to(base))for old,key,base in path_slots}
 mapping.update({sha:refs[key]['sha256']for key,sha in old_hashes.items()if key in(('command_template','terminal_contract')if role=='confirmer'else tuple(k for k in old_hashes if k!='terminal_contract'))})
 class Expected(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str and node.value in mapping:node.value=mapping[node.value]
   return node
 expected=Expected().visit(copy.deepcopy(oldtree))
 if role=='issuer':
  kept=[];removed_assign=[];removed_functions=[];removed_calls=[];removed_assertions=[]
  for node in newtree.body:
   if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in constant_values:
    name=node.targets[0].id;check('exact inserted constant '+name,ast.literal_eval(node.value)==constant_values[name]);removed_assign.append(name)
   elif isinstance(node,ast.FunctionDef)and node.name in helper_names:
    check('exact fragment function '+node.name,ast.get_source_segment(candidate.decode(),node)==ast.get_source_segment(fragment.decode(),next(n for n in ast.parse(fragment).body if isinstance(n,ast.FunctionDef)and n.name==node.name)));removed_functions.append(node.name)
   elif isinstance(node,ast.Expr)and isinstance(node.value,ast.Call)and isinstance(node.value.func,ast.Name)and node.value.func.id in ('include_explicit_controls','validate_expanded_closure'):
    check('closure call has no arguments '+node.value.func.id,not node.value.args and not node.value.keywords);removed_calls.append(node.value.func.id)
   elif isinstance(node,ast.Assert)and ast.dump(node.test,include_attributes=False)==ast.dump(ast.parse('len(pins)==EXPECTED_U_FILES and total==EXPECTED_U_BYTES',mode='eval').body,include_attributes=False):removed_assertions.append(node)
   else:kept.append(node)
  check('five constants only',set(removed_assign)==set(constant_values)and len(removed_assign)==5)
  check('four helpers only',set(removed_functions)==helper_names and len(removed_functions)==4)
  check('one include and one final closure call',removed_calls==['include_explicit_controls','validate_expanded_closure'])
  check('one exact final census assertion',len(removed_assertions)==1)
  newtree=ast.Module(body=kept,type_ignores=[])
  text=candidate.decode()
  check('explicit closure before exactly two direct directories',text.index('include_explicit_controls()\nfor folder in (')>text.index("'writer_source_root_review'" )if "'writer_source_root_review'"in text else 'include_explicit_controls()\nfor folder in ('in text)
  check('two bounded nonrecursive directory branches preserved',text.count('children=sorted(folder.iterdir());assert len(children)<=32')==1)
  check('final closure after11 descriptor reads and exclusions',text.index('validate_expanded_closure()\ntotal=0;sizes={}')>text.index("assert not any(p==q or p.startswith(q+'/')for p in pins for q in excluded)"))
  check('exact census after unchanged physical caps', 'assert len(pins)+2<=16384 and total<2*2**30\nassert len(pins)==EXPECTED_U_FILES and total==EXPECTED_U_BYTES'in text)
 else:
  check('exact own128MiB journal exception preserved',"128*2**20 if p == A/'physical-capture.json' else 64*2**20"in candidate.decode())
  check('confirmer derives count dynamically','expected_count=selection[\'input_count_without_capsule_report\']+1'in candidate.decode())
 check(role+' entire remaining AST exact',ast.dump(newtree,include_attributes=False)==ast.dump(expected,include_attributes=False))
 olddefs={n.name:ast.get_source_segment(baseline.decode(),n)for n in oldtree.body if isinstance(n,ast.FunctionDef)}
 for node in ast.parse(candidate).body:
  if isinstance(node,ast.FunctionDef)and node.name in olddefs:check(role+' helper byte preservation '+node.name,ast.get_source_segment(candidate.decode(),node)==olddefs[node.name])
 check(role+' original helper count',len(olddefs)==(6 if role=='issuer' else 5))
 check(role+' source flags remain false',all(conservation[k]is False for k in ('runtime_controls_created','runtime_admission','execution_authorization','proof_acceptance','full_port_complete')))
 role_results[role]={'candidate_sha256':digest(candidate),'literal_occurrences':conservation['literal_occurrences'],'all_original_helpers_and_remaining_AST_preserved':True,'candidate_written':False,'candidate_executed':False}
def changed_record(key,change,extra=False):
 p=copy.deepcopy(params);m=dict(metadata);ref=p['extra_review_maps'][0]['descriptor']if extra else p['descriptors'][key]
 value=json.loads(m[ref['path']]);change(value);raw=enc(value);m[ref['path']]=raw;ref['sha256']=digest(raw)
 if not extra and key in ('capsule_template','command_template','terminal_contract'):
  rr=p['descriptors']['boundary_source_root_review'];rv=json.loads(m[rr['path']]);rv['checked_files'][ref['path']]=ref['sha256'];rb=enc(rv);m[rr['path']]=rb;rr['sha256']=digest(rb)
 return p,m
def reject_change(label,key,change,extra=False):
 p,m=changed_record(key,change,extra);refuse(label,lambda:ns['transform']('issuer',baselines['issuer'],p,m,fragment))
for key in late_paths:
 reject_change('late hash must stay NULL '+key,'capsule_template',lambda d,key=key:d[key].__setitem__('sha256',refs['boundary_source_root_review']['sha256']if key=='root_source_review'else'f'*64))
for key in ('source','original_binding'):
 reject_change('fixed hash cannot become NULL '+key,'capsule_template',lambda d,key=key:d[key].__setitem__('sha256',None))
for key in ('capsule_template','command_template','terminal_contract'):
 reject_change('root clearance must cover exact template '+key,'boundary_source_root_review',lambda d,key=key:d['checked_files'].pop(refs[key]['path']))
for actual,rows in [('capture_actual_acceptance',cap_checked),('absence_actual_acceptance',scan_checked)]:
 for path in rows:
  reject_change('all late accepted pins required '+path,actual,lambda d,path=path:d['checked_files'].pop(path))
for key in ('capture_actual_acceptance','absence_actual_acceptance','boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 reject_change('explicit root issuer required '+key,key,lambda d:d.pop('issuer'))
for key in ('boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 reject_change('execution authority rejected '+key,key,lambda d:d.__setitem__('execution_authorization',True))
 reject_change('integer source pass rejected '+key,key,lambda d:d.__setitem__('source_review_passed',1))
for key,change in [('bootstrap',lambda d:d['argv'].__setitem__(4,'pass')),('interpreter',lambda d:d['argv'].__setitem__(0,'/bin/false')),('cwd',lambda d:d.__setitem__('cwd','/tmp')),('late argument',lambda d:d['argv'].__setitem__(-1,'issued')),('integer authority',lambda d:d.__setitem__('execution_authorization',0))]:
 reject_change('authenticated command mutation '+key,'command_template',change)
reject_change('terminal field mutation','terminal_contract',lambda d:d['collection_fields'].__setitem__(0,'wrong'))
reject_change('terminal validator mutation','terminal_contract',lambda d:d.__setitem__('extra','wrong'))
for key in ('scan_raw','scan_activation','scan_outcome','preparation_outcome'):
 reject_change('late template self cycle '+key,'capsule_template',lambda d,key=key:d[key].__setitem__('path',paths['root_launch_directory']+'/late.json'))
reject_change('preissued capsule map','capsule_template',lambda d:d.__setitem__('input_refs',{first:'1'*64}))
reject_change('preissued capsule time','capsule_template',lambda d:d.__setitem__('recorded_utc','2026-12-11T00:00:00Z'))
reject_change('history omitted','preparation_result',lambda d:d['complete_input_refs'].pop(history['path']))
reject_change('original hash changed','preparation_result',lambda d:d['complete_input_refs'].__setitem__(first,'f'*64))
for key in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory'):
 for suffix in ('','/descendant'):
  reject_change('extra map forbids '+key+suffix,None,lambda d,key=key,suffix=suffix:d.__setitem__('checked_files',{paths[key]+suffix:'f'*64}),True)
for label,change in [('actual pass not source',lambda d:d.__setitem__('source_review_passed',False)),('proof authority',lambda d:d.__setitem__('proof_acceptance',True)),('runtime authority',lambda d:d.__setitem__('execution_authorization',True)),('source conflict',lambda d:d.__setitem__('checked_files',{first:'f'*64}))]:
 reject_change('extra review '+label,None,change,True)
for key,value in [('field','recursive_descriptors'),('required_pass_field','actual_full_preparation_accepted'),('declared_count',True),('declared_count',2),('role','UPPERCASE')]:
 p=copy.deepcopy(params);p['extra_review_maps'][0][key]=value
 refuse('shallow authority '+key+' '+repr(value),lambda:ns['transform']('issuer',baselines['issuer'],p,metadata,fragment))
for key,value in [('expected_u_files',True),('expected_u_files',2),('expected_u_files',16383),('expected_u_bytes',True),('expected_u_bytes',0),('expected_u_bytes',2*2**30),('proof_acceptance',0)]:
 p=copy.deepcopy(params);p[key]=value
 refuse('explicit U parameter '+key+' '+repr(value),lambda:ns['transform']('issuer',baselines['issuer'],p,metadata,fragment))
# Execute only four new helper definitions with bounded fictional callback bytes.
pins=dict(prepared['complete_input_refs']);old_extra=str(O/'FICTIONAL_SOURCE_ONLY/old-retained-control.json');pins[old_extra]='a'*64
calls=[]
def add(path,sha):
 assert path not in pins or pins[path]==sha;pins[path]=sha
def fake_read(path,sha):
 calls.append(path);raw=metadata[path];assert digest(raw)==sha;add(path,sha);return raw
runtime={'Path':PurePosixPath,'R':str(R),'C':str(C),'json':json,'pins':pins,'read':fake_read,'add':add,'binding':copy.deepcopy(binding),'prepared':copy.deepcopy(prepared),'EXPLICIT_CONTROL_REFS':copy.deepcopy(params['extra_control_refs']),'EXPLICIT_REVIEW_MAPS':copy.deepcopy(params['extra_review_maps']),'EXPLICIT_FORBIDDEN':constant_values['EXPLICIT_FORBIDDEN']}
defs=[n for n in ast.parse(fragment).body if isinstance(n,ast.FunctionDef)]
exec(compile(ast.Module(body=defs,type_ignores=[]),'<independent fictional closure callbacks>','exec',dont_inherit=True,optimize=0),runtime)
runtime['include_explicit_controls']();runtime['validate_expanded_closure']()
check('only supplying metadata read',calls==[direct['path'],extra_ref['path']])
check('exact shallow union with prior control preserved',pins=={**prepared['complete_input_refs'],old_extra:'a'*64,direct['path']:direct['sha256'],extra_ref['path']:extra_ref['sha256'],extra_leaf:'8'*64})
check('arbitrary nested descriptor not followed',extra_review['nested_ignored']['path']not in pins)
for p in (paths['root_launch_directory']+'/late','/etc/passwd',history['path']+'/../evil'):
 refuse('runtime descriptor path refusal '+p,lambda:runtime['explicit_descriptor']({'path':p,'sha256':'b'*64}))
for key in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory'):
 for suffix in ('','/late'):
  path=paths[key]+suffix;pins[path]='c'*64
  refuse('final whole map rejects late '+key+suffix,runtime['validate_expanded_closure']);del pins[path]
saved=pins[first];pins[first]='d'*64
refuse('runtime original hash cannot change',runtime['validate_expanded_closure']);pins[first]=saved
saved=pins.pop(history['path']);refuse('runtime history cannot disappear',runtime['validate_expanded_closure']);pins[history['path']]=saved
saved=dict(pins)
while len(pins)<16382:pins[str(O/'FICTIONAL_SOURCE_ONLY'/('leaf'+str(len(pins))))]='e'*64
runtime['validate_expanded_closure']();checks.append('16382 U slots reserve K and R')
pins[str(O/'FICTIONAL_SOURCE_ONLY/overflow')]='f'*64
refuse('16383 U slot refusal',runtime['validate_expanded_closure']);pins.clear();pins.update(saved)
for raw in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}',b'{"x":-1e999}'):
 refuse('source strict JSON '+raw.decode(),lambda:ns['strict'](raw))
 refuse('runtime strict JSON '+raw.decode(),lambda:runtime['explicit_review_json'](raw))
blocker=doc(O/'template-cycle-blocker.json','5a880145111a10016fdab7bdf6376fb55e94502aede6434af05bbfccb77d49c1')
late_loop=doc(O/'late-loop-checks.json','a2b1b0f5fd326fc386c261f0088742cf1733ea565498ebb3473736025875b5b0')
check('prior04 review explicitly superseded',blocker['source_review_passed']is False and len(blocker['blocking_findings'])==2)
check('unchanged late loop15 independent checks',late_loop['check_count']==15 and late_loop['actual_control_invoked']is False)
read(Path(__file__))
record={'schema':'promotion_v13_boundary_control_independent_source_review_v2','source_review_passed':True,'blocking_findings':[],'reviewer':'/root/control_adapters/request_controls_peer','source_author':'/root/control_adapters/boundary_inventory','check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'source':{'path':str(A/'build.draft05.py'),'sha256':checked[str(A/'build.draft05.py')]},'fragment':{'path':str(A/'extra_closure.py'),'sha256':checked[str(A/'extra_closure.py')]},'author_manifest':{'path':str(A/'manifest-v3.json'),'sha256':checked[str(A/'manifest-v3.json')]},'author_freeze':{'path':str(A/'freeze-v3.json'),'sha256':checked[str(A/'freeze-v3.json')]},'roles':role_results,'four_issuer_insertion_sites_and_all_other_AST_conserved':True,'final_closure_runs_after_all_template_reads_before_census':True,'exact_initial_history_and_prior_union_preserved':True,'only_explicit_supplying_metadata_and_shallow_checked_maps_followed':True,'same_two_direct_directories_and_existing_journal_exception':True,'fixture_scope':'Only fictional in-memory candidate sources and new helper callbacks. No original consumer top-level, physical payload, provider, control issuance or acceptance executed.','acyclic_two_fixed_nine_NULL_template_validated':True,'late_loop_independent_check_count':15,'prior_draft04_and_peer_review_superseded':{'path':str(O/'template-cycle-blocker.json'),'sha256':'5a880145111a10016fdab7bdf6376fb55e94502aede6434af05bbfccb77d49c1'},'all_final_parameters_resolved':False,'complete_physical_budget_admitted':False,'operational_source_placement_performed':False,'actual_control_invoked':False,'actual_acceptance_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(O/'review.json').open('x')as f:json.dump(record,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_review_passed':True,'check_count':len(checks),'checked_files':len(checked),'review_sha256':digest((O/'review.json').read_bytes()),'actual_control_invoked':False,'full_port_complete':False},sort_keys=True))
