"""Pure held boundary issuer/confirmer transforms. No I/O or consumer execution."""
import ast,copy,hashlib,json,math,re
from pathlib import PurePosixPath
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence'
P='persistent-string-promotion-'
BASELINES={
 'issuer':{'path':E+'/'+P+'final-boundary-review-root-launch-v8/issue-capsule.py','sha256':'e283c49485e00c3a28e6361d5cbba2e63fb008e4d76d64cc784f4a165de732b1'},
 'confirmer':{'path':E+'/'+P+'final-boundary-review-root-launch-v8/confirm-boundary.py','sha256':'764d2cd89173b4b9543a22b06d8e33d6635f0873f3ab8beaf26b5fa87253e696'},
}
PROPOSAL={'path':E+'/'+P+'v13-root-path-proposal-v1/paths.json','sha256':'bd36b9ea0041cd2ceedac014f20bec0a0d1c0337fd6606e57f6b4eb1ccc58f86'}
FRAGMENT_SHA='630284c3a7ca1e36d85963df747027577eebf8e579f4c4fa8572337590c0c74e'
BASELINE_TEMPLATES={
 'capsule':{'path':E+'/'+P+'final-boundary-review-source-v6/capsule-template.json','sha256':'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e'},
 'command':{'path':E+'/'+P+'final-boundary-review-source-v6/command-template.json','sha256':'f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b'},
 'terminal':{'path':E+'/'+P+'final-boundary-review-source-v6/terminal-collection-contract.json','sha256':'da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f'},
}
COLLECTOR_CONTRACT={'path':E+'/'+P+'final-absence-source-v7/terminal-collection-contract.json','sha256':'677205d92f46b93c5b2c200f346e1841beade07a77cada35e6fcf1591c438a71'}
NULL_CAPSULE_FIELDS=('root_source_review','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence')
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
PATH_KEYS=set('source_directory root_launch_directory binding preparation_result capture_actual_acceptance absence_actual_acceptance boundary_source_root_review capture_source_root_review absence_source_root_review writer_source_root_review preparation_root_launch_directory absence_root_launch_directory capsule boundary_output writer_output writer_request boundary_acceptance gate'.split())
OLD_HASHES={
 'binding':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448',
 'preparation_result':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09',
 'capture_actual_acceptance':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1',
 'absence_actual_acceptance':'8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702',
 'boundary_source_root_review':'19c052d555a6617d8b565967bdf58e545af48aaf94923d546122c4c433da2274',
 'capture_source_root_review':'0027b415ac4bdb6e5ae9067019616e281df4fc5e51118fd730590f96b5eb81b3',
 'absence_source_root_review':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a',
 'writer_source_root_review':'767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e',
 'capsule_template':'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e',
 'command_template':'f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b',
 'terminal_contract':'da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f',
}
PATH_LITERALS={
 P+'final-boundary-review-source-v6':('source_directory',E),
 P+'final-boundary-review-root-launch-v8':('root_launch_directory',E),
 P+'boundary-selection-v9-draft/boundary-bindings.draft.json':('binding',E),
 P+'boundary-bindings-v7/preparation-result.json':('preparation_result',E),
 P+'boundary-preparation-root-actual-acceptance-v7.json':('capture_actual_acceptance',C),
 P+'final-absence-root-actual-terminal-review-v4.json':('absence_actual_acceptance',C),
 P+'final-boundary-review-root-source-review-v6.json':('boundary_source_root_review',C),
 P+'boundary-preparation-root-source-review-v8.json':('capture_source_root_review',C),
 P+'final-absence-root-source-review-v6.json':('absence_source_root_review',C),
 P+'gate-materialization-root-source-review-v5.json':('writer_source_root_review',C),
 P+'boundary-preparation-root-launch-v9':('preparation_root_launch_directory',E),
 P+'final-absence-root-launch-v7':('absence_root_launch_directory',E),
 P+'final-boundary-review-root-capsule-v8.json':('capsule',C),
 P+'final-boundary-review-v8':('boundary_output',E),
 P+'gate-materialization-v8':('writer_output',E),
 P+'gate-materialization-root-request-v8.json':('writer_request',C),
 P+'final-boundary-review-root-actual-acceptance-v8.json':('boundary_acceptance',C),
 P+'boundary-bindings-v7/root-one-shot-gate.json':('gate',E),
}
def need(value,message):
 if not value:raise ValueError(message)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def path(value,cloud=True):
 need(type(value)is str and 1<len(value)<=4096 and value.startswith('/')and '\x00'not in value and '\\'not in value,'canonical path primitive')
 q=PurePosixPath(value);need(str(q)==value and '..'not in q.parts and all(p!='.env'and not p.endswith('.env')for p in q.parts),'canonical non-environment path')
 need(not cloud or value.startswith(C+'/'),'finite cloud source/control path')
 return value
def descriptor(value,cloud=True):
 need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor');path(value['path'],cloud)
 need(type(value['sha256'])is str and re.fullmatch('[0-9a-f]{64}',value['sha256'])is not None,'full concrete SHA256')
 return value
def pairs(items):
 out={}
 for k,v in items:need(k not in out,'unique JSON keys');out[k]=v
 return out
def finite(text):
 value=float(text);need(math.isfinite(value),'finite JSON number');return value
def strict(raw):return json.loads(raw,object_pairs_hook=pairs,parse_float=finite,parse_constant=lambda x:(_ for _ in()).throw(ValueError('finite JSON')))
def forbidden_paths(paths):
 return sorted({paths[k]for k in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory')})
def pin_allowed(p,h,forbidden):
 descriptor({'path':p,'sha256':h},False)
 need(p.startswith(R+'/')or p.startswith('/workspace/.proof-native/')or p.startswith('/workspace/.proof-linux/')or(p=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'and h=='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'),'same finite physical path domains')
 need(not any(p==v or p.startswith(v+'/')for v in forbidden),'future output or self cycle')
def validate_parameters(value,metadata):
 need(type(value)is dict and set(value)=={'schema','paths','descriptors','extra_control_refs','extra_review_maps','expected_u_files','expected_u_bytes',*FALSE},'closed explicit held parameter fields')
 need(value['schema']=='promotion_v13_boundary_control_parameters_v1'and all(value[k]is False for k in FALSE),'held source parameters')
 need(type(metadata)is dict and all(type(k)is str and type(v)is bytes and len(v)<=16*2**20 for k,v in metadata.items())and sum(map(len,metadata.values()))<=128*2**20,'bounded explicit source metadata')
 def raw(ref):
  descriptor(ref);b=metadata.get(ref['path']);need(type(b)is bytes and sha(b)==ref['sha256'],'authenticated exact source metadata '+ref['path']);return b
 def doc(ref):return strict(raw(ref))
 proposed=doc(PROPOSAL)['paths'];paths=value['paths'];refs=value['descriptors']
 need(type(paths)is dict and set(paths)==PATH_KEYS,'closed role path slots')
 for v in paths.values():path(v)
 fixed={'source_directory':proposed['boundary']['HERE'],'root_launch_directory':str(PurePosixPath(proposed['writer']['BOUNDARY_COLLECTION']).parent),'binding':proposed['capture']['BINDING'],'preparation_result':proposed['capture']['DEST']+'/preparation-result.json','capture_actual_acceptance':proposed['boundary']['ROOT_PREPARATION_ACCEPTANCE'],'boundary_source_root_review':proposed['boundary']['ROOT_REVIEW'],'capture_source_root_review':proposed['capture']['RUNNER_REVIEW'],'absence_source_root_review':C+'/'+P+'final-absence-root-source-review-v7.json','writer_source_root_review':proposed['writer']['ROOT_REVIEW'],'capsule':proposed['boundary']['CAPSULE'],'boundary_output':proposed['boundary']['OUT'],'writer_output':proposed['writer']['ATTEMPT'],'writer_request':proposed['writer']['REQUEST'],'boundary_acceptance':proposed['writer']['BOUNDARY_ACCEPTANCE'],'gate':proposed['boundary']['GATE']}
 need(all(paths[k]==v for k,v in fixed.items()),'root proposed role paths preserved')
 need(len(set(paths.values()))==len(paths),'distinct role paths')
 for key in ('source_directory','root_launch_directory','preparation_root_launch_directory','absence_root_launch_directory','boundary_output','writer_output'):need(paths[key].startswith(E+'/'),'explicit evidence directory')
 need(type(refs)is dict and set(refs)==set(OLD_HASHES),'exact eleven control descriptor roles')
 docs={}
 for k,v in refs.items():
  expected=paths[k]if k in paths else paths['source_directory']+'/'+{'capsule_template':'capsule-template.json','command_template':'command-template.json','terminal_contract':'terminal-collection-contract.json'}[k]
  descriptor(v);need(v['path']==expected,'exact descriptor path '+k);docs[k]=doc(v)
 binding,prepared=docs['binding'],docs['preparation_result'];history=prepared['history_ref']
 need(binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'and type(binding['input_refs'])is dict and 0<len(binding['input_refs'])<16384,'unchanged binding schema and history reservation')
 need(prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','V13 preparation')
 descriptor(history);need(history['path']not in binding['input_refs']and prepared['complete_input_refs']=={**binding['input_refs'],history['path']:history['sha256']},'exact initial selection plus history')
 for k in ('capture_actual_acceptance','absence_actual_acceptance'):
  d=docs[k];need(d.get('issuer')=='root'and d.get('proof_acceptance')is False and d.get('full_port_complete')is False,'no proof authority in actual control')
 need(docs['capture_actual_acceptance'].get('schema')=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and docs['capture_actual_acceptance']['actual_full_preparation_accepted']is True and docs['capture_actual_acceptance']['preparation_result']==refs['preparation_result'],'accepted exact preparation descriptor')
 need(docs['absence_actual_acceptance'].get('schema')=='persistent_string_promotion_final_absence_root_actual_terminal_review_v1'and docs['absence_actual_acceptance']['full_actual_collection_verified']is True,'fresh scan reviewed control')
 for k in ('boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
  d=docs[k];need(d.get('issuer')=='root'and d.get('execution_authorization',False)is False and d.get('source_review_passed')is True and d.get('blocking_findings')==[]and d.get('proof_acceptance')is False and d.get('full_port_complete')is False and type(d.get('checked_files'))is dict,'positive exact source clearance '+k)
 capsule=docs['capsule_template'];command=docs['command_template'];terminal=docs['terminal_contract']
 old_capsule=doc(BASELINE_TEMPLATES['capsule']);collector_contract=doc(COLLECTOR_CONTRACT)
 need(collector_contract['schema']=='persistent_string_promotion_final_absence_terminal_contract_v1','exact reviewed selected collector contract')
 need(paths['absence_root_launch_directory']+'/tool-terminal-collection.json'==collector_contract['collection_path'],'selected collector exact root launch path')
 cap_actual=docs['capture_actual_acceptance'];scan_actual=docs['absence_actual_acceptance']
 for actual in (cap_actual,scan_actual):need(type(actual.get('checked_files'))is dict,'explicit actual accepted checked map')
 for actual,key in ((cap_actual,'preparation_result'),(cap_actual,'tool_terminal_collection'),(scan_actual,'tool_terminal_collection'),(scan_actual,'final_absence')):
  ref=descriptor(actual[key]);need(actual['checked_files'].get(ref['path'])==ref['sha256'],'actual accepted descriptor in its exact checked map')
 need(cap_actual['tool_terminal_collection']['path']==paths['preparation_root_launch_directory']+'/tool-terminal-collection.json','exact accepted preparation collection path')
 need(scan_actual['tool_terminal_collection']['path']==collector_contract['collection_path'],'exact accepted scan collection path')
 scan_out=str(PurePosixPath(collector_contract['outcome_path']).parent)
 need(scan_actual['final_absence']['path']==scan_out+'/root-one-shot-absence.json','exact selected collector absence path')
 null_paths={'root_source_review':paths['boundary_source_root_review'],'original_preparation':paths['preparation_result'],'preparation_collection':cap_actual['tool_terminal_collection']['path'],'preparation_outcome':proposed['capture']['ATTEMPT']+'/outcome.json','scan_activation':collector_contract['root_activation_path'],'scan_collection':collector_contract['collection_path'],'scan_outcome':collector_contract['outcome_path'],'scan_raw':scan_out+'/raw-scan.json','final_absence':scan_actual['final_absence']['path']}
 need(set(null_paths)==set(NULL_CAPSULE_FIELDS)and {k for k,v in old_capsule.items()if type(v)is dict and v.get('sha256','not-null')is None}==set(NULL_CAPSULE_FIELDS),'frozen exact nine NULL capsule slots')
 for k,p in null_paths.items():
  path(p)
  if k=='root_source_review':h=refs['boundary_source_root_review']['sha256']
  elif k in ('original_preparation','preparation_collection','preparation_outcome'):h=cap_actual['checked_files'].get(p)
  else:h=scan_actual['checked_files'].get(p)
  pin_allowed(p,h,forbidden_paths(paths))
 need(capsule['schema']=='persistent_string_promotion_final_boundary_review_capsule_v1'and len(capsule)==20,'unchanged exact20 capsule schema')
 descriptor(capsule['source']);descriptor(capsule['original_binding'])
 need(capsule['source']['path']==paths['source_directory']+'/review.py'and docs['boundary_source_root_review']['checked_files'].get(capsule['source']['path'])==capsule['source']['sha256'],'root clearance covers exact boundary source')
 need(capsule['original_binding']==refs['binding'],'fixed original binding descriptor remains complete')
 for k in ('source','original_binding'):pin_allowed(capsule[k]['path'],capsule[k]['sha256'],forbidden_paths(paths))
 expected_capsule=old_capsule
 expected_capsule['source']=capsule['source'];expected_capsule['original_binding']=refs['binding']
 for k,p in null_paths.items():expected_capsule[k]={'path':p,'sha256':None}
 canonical=lambda value:json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)
 need(canonical(capsule)==canonical(expected_capsule),'exact inert two-fixed nine-NULL capsule template; own root review SHA must remain NULL')
 for k in ('capsule_template','command_template','terminal_contract'):
  need(docs['boundary_source_root_review']['checked_files'].get(refs[k]['path'])==refs[k]['sha256'],'concrete boundary source clearance covers exact template '+k)
 need(command['schema']=='persistent_string_promotion_final_boundary_review_command_template_v2'and len(command['argv'])==9 and command['argv'][-1]is None and command['argv'][5:8]==[capsule['source']['path'],capsule['source']['sha256'],capsule['source']['sha256']]and command['capsule_path']==paths['capsule'],'unchanged exact9 boundary command')
 need(terminal['schema']=='persistent_string_promotion_final_boundary_review_terminal_contract_v2'and len(terminal['collection_fields'])==11 and terminal['collection_path']==paths['root_launch_directory']+'/tool-terminal-collection.json'and terminal['outcome_path']==paths['boundary_output']+'/outcome.json','full11 terminal and exact future output paths')
 expected_command=doc(BASELINE_TEMPLATES['command']);expected_command['argv'][5:8]=[capsule['source']['path'],capsule['source']['sha256'],capsule['source']['sha256']];expected_command['capsule_path']=paths['capsule']
 expected_terminal=doc(BASELINE_TEMPLATES['terminal']);expected_terminal['collection_path']=paths['root_launch_directory']+'/tool-terminal-collection.json';expected_terminal['outcome_path']=paths['boundary_output']+'/outcome.json'
 canonical=lambda value:json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)
 need(canonical(command)==canonical(expected_command),'every other command/bootstrap/authority field preserved')
 need(canonical(terminal)==canonical(expected_terminal),'every other terminal field and exact validator preserved')
 for d in (binding,prepared,capsule,command,terminal):need(d.get('proof_acceptance')is False and d.get('full_port_complete')is False,'held controls grant no proof authority')
 controls=value['extra_control_refs'];authorities=value['extra_review_maps']
 need(type(controls)is list and type(authorities)is list and len(controls)+len(authorities)<=16382,'finite explicit additions')
 forbidden=forbidden_paths(paths);addition={};observed={}
 def add(p,h):
  pin_allowed(p,h,forbidden);need(p not in addition or addition[p]==h,'extra path/hash conflict');addition[p]=h
 for ref in controls:
  descriptor(ref);need(ref['path']not in observed,'unique extra authority path');observed[ref['path']]=ref['sha256'];raw(ref);add(ref['path'],ref['sha256'])
 roles=set()
 for authority in authorities:
  need(type(authority)is dict and set(authority)=={'role','descriptor','field','required_pass_field','declared_count'},'closed shallow source-map authority')
  role=authority['role'];need(type(role)is str and re.fullmatch('[a-z][a-z0-9_]{0,63}',role)is not None and role not in roles,'unique named source-map authority');roles.add(role)
  need(authority['field']=='checked_files'and authority['required_pass_field']in('source_review_passed','fragment_contract_review_passed'),'only explicit shallow checked source map')
  ref=descriptor(authority['descriptor']);need(ref['path']not in observed,'unique extra authority path');observed[ref['path']]=ref['sha256'];review=doc(ref);add(ref['path'],ref['sha256'])
  need(review.get(authority['required_pass_field'])is True and review.get('blocking_findings',[])==[]and review.get('execution_authorization',False)is False and review.get('proof_acceptance')is False and review.get('full_port_complete')is False,'source review has no runtime authority')
  count=authority['declared_count'];pins=review['checked_files']
  need(type(count)is int and 0<count<=16384 and type(pins)is dict and len(pins)==count,'exact explicit source map cardinality')
  for p,h in pins.items():add(p,h)
 # Authenticate extra maps only, and compare their declared pairs to the accepted
 # original preparation. No leaf payload bytes are read here.
 for p,h in prepared['complete_input_refs'].items():
  pin_allowed(p,h,forbidden);need(p not in addition or addition[p]==h,'extra controls preserve original preparation pins')
 count,total=value['expected_u_files'],value['expected_u_bytes']
 need(type(count)is int and 0<count<=16382 and count>=len(prepared['complete_input_refs']),'explicit complete U count reserves capsule and report')
 need(type(total)is int and 0<total<2*2**30,'explicit complete U byte census under unchanged issuer limit')
 return paths,refs,forbidden
def definitions(source):
 return {n.name:ast.get_source_segment(source,n)for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def once(source,before,after):
 need(source.count(before)==1,'one exact source anchor '+before[:80]);return source.replace(before,after)
def transform(role,baseline,parameters,metadata,fragment):
 need(role in BASELINES and type(baseline)is bytes and sha(baseline)==BASELINES[role]['sha256'],'exact frozen operational baseline')
 paths,refs,forbidden=validate_parameters(parameters,metadata)
 need(type(fragment)is bytes and sha(fragment)==FRAGMENT_SHA,'exact added closure fragment')
 fragment_text=fragment.decode();fragment_defs=definitions(fragment_text)
 need(set(fragment_defs)=={'explicit_descriptor','explicit_review_json','include_explicit_controls','validate_expanded_closure'},'four exact added definitions')
 old=baseline.decode();tree=ast.parse(old)
 present={n.value for n in ast.walk(tree)if isinstance(n,ast.Constant)and type(n.value)is str}
 selected={k:v for k,v in PATH_LITERALS.items()if k in present}
 mapping={old_path:str(PurePosixPath(paths[key]).relative_to(base))for old_path,(key,base)in selected.items()}
 hash_roles=['command_template','terminal_contract']if role=='confirmer'else[k for k in OLD_HASHES if k!='terminal_contract']
 mapping.update({OLD_HASHES[k]:refs[k]['sha256']for k in hash_roles})
 raw=baseline;offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[];hits={k:0 for k in mapping}
 for n in ast.walk(tree):
  if isinstance(n,ast.Constant)and type(n.value)is str and n.value in mapping:
   hits[n.value]+=1;edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,repr(mapping[n.value]).encode()))
 need(all(hits.values()),'every exact literal replacement occurs')
 for start,end,replacement in sorted(edits,reverse=True):raw=raw[:start]+replacement+raw[end:]
 new=raw.decode()
 class Expected(ast.NodeTransformer):
  def visit_Constant(self,n):
   if type(n.value)is str and n.value in mapping:n.value=mapping[n.value]
   return n
 need(ast.dump(Expected().visit(copy.deepcopy(tree)),include_attributes=False)==ast.dump(ast.parse(new),include_attributes=False),'literal transform has no other AST difference')
 need(definitions(old)==definitions(new),'every old helper byte and AST preserved')
 insertions=[]
 if role=='issuer':
  need(not(set(fragment_defs)&set(definitions(new))),'new helper names absent')
  values={'EXPLICIT_CONTROL_REFS':parameters['extra_control_refs'],'EXPLICIT_REVIEW_MAPS':parameters['extra_review_maps'],'EXPLICIT_FORBIDDEN':forbidden,'EXPECTED_U_FILES':parameters['expected_u_files'],'EXPECTED_U_BYTES':parameters['expected_u_bytes']}
  prefix='\n'.join(k+'='+repr(v)for k,v in values.items())+'\n\n'+ '\n\n'.join(fragment_defs[k]for k in ('explicit_descriptor','explicit_review_json','include_explicit_controls','validate_expanded_closure'))+'\n\n'
  before='binding_path=';after=prefix+before;new=once(new,before,after);insertions.append((before,after))
  before='for folder in (';after='include_explicit_controls()\n'+before;new=once(new,before,after);insertions.append((before,after))
  before='total=0;sizes={}';after='validate_expanded_closure()\n'+before;new=once(new,before,after);insertions.append((before,after))
  before='assert len(pins)+2<=16384 and total<2*2**30';after=before+'\nassert len(pins)==EXPECTED_U_FILES and total==EXPECTED_U_BYTES';new=once(new,before,after);insertions.append((before,after))
  restored=new
  for before,after in reversed(insertions):restored=once(restored,after,before)
  need(restored==raw.decode(),'only exact four named insertion sites')
  need(all(definitions(new)[k]==v for k,v in definitions(old).items()),'all six original issuer helpers byte-identical')
  need(all(definitions(new)[k]==v for k,v in fragment_defs.items()),'exact four added closure helpers')
 else:
  need("128*2**20 if p == A/'physical-capture.json' else 64*2**20"in new,'exact existing own-journal metadata exception unchanged')
 ast.parse(new);compile(new,'<inert boundary control source>','exec',dont_inherit=True,optimize=0)
 report={'schema':'promotion_v13_boundary_control_conservation_v1','role':role,'baseline':BASELINES[role],'candidate_sha256':sha(new.encode()),'literal_occurrences':len(edits),'literal_mapping':mapping,'preserved_helper_names':list(definitions(old)),'all_original_helper_bytes_unchanged':True,'added_helpers':list(fragment_defs)if role=='issuer'else[],'only_four_named_issuer_insertion_sites':role=='issuer','same_two_bounded_direct_directories':True,'same_closed_capsule_command_terminal_schemas':True,'same_physical_caps_and_confirmer_journal_exception':True,'explicit_U_census_required_at_issuance':role=='issuer','all_final_concrete_parameters_resolved_here':False,'actual_payload_or_provider_operation':False,'runtime_controls_created':False,'runtime_admission':False,**FALSE}
 return new.encode(),report
