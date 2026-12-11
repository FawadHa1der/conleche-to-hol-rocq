"""Independent finite retry-source review; no operational target entrypoint runs."""
import argparse,ast,copy,datetime,hashlib,json,stat
from pathlib import Path,PurePosixPath
from types import SimpleNamespace
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';O=Path(__file__).parent
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v8'
OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'
OUT=E/'persistent-string-promotion-final-boundary-review-root-launch-v8'
A=E/'persistent-string-promotion-final-boundary-review-v8'
checked={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=64*2**20
 b=p.read_bytes();d=sha(b);assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def descriptor(row):return {'path':row['path'],'sha256':row['sha256']}
def fetch(row):return read(row['path'],row['sha256'])
def check(label,value):
 assert value,label;checks.append(label)
def reject(label,call,reason=None):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError)as error:
  assert reason is None or reason in str(error),(label,str(error),reason);checks.append(label)
 else:raise AssertionError('unexpected acceptance: '+label)
def defs(raw):
 text=raw.decode();return {n.name:ast.get_source_segment(text,n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def selected(raw,names,scope):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names]
 assert {n.name for n in nodes}==set(names)
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure source definitions>','exec'),scope);return scope
def source_scope(raw):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))]
 scope={'__name__':'independent_inert_definitions_only'}
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<inert generator definitions only>','exec'),scope);return scope
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
parser=argparse.ArgumentParser();parser.add_argument('--configuration-path',required=True);parser.add_argument('--configuration-sha256',required=True);args=parser.parse_args()
config=doc(args.configuration_path,args.configuration_sha256)
check('review configuration is source only',config['execution_authorization']is False and config['proof_acceptance']is False and config['full_port_complete']is False)
for key in ('component_manifest','component_freeze','final_manifest','final_freeze','correction_manifest','correction_freeze'):
 value=doc(**{'p':config[key]['path'],'h':config[key]['sha256']})
 if key.endswith('_manifest'):
  check(key+' finite declared file count',value.get('file_count',len(value['files']))==len(value['files'])and 0<len(value['files'])<=128)
  for p,h in value['files'].items():read(p,h)
 else:
  manifest_key=key.replace('_freeze','_manifest')
  check(key+' selects exact immutable manifest',value['manifest']==config[manifest_key])
adapter=read(H/'adapt.py','7c70eb6ff53e066d4881dcd8f2684ec146f29ebeb72e6faa39375c18f4b6d9ba')
pending=doc(H/'PARAMETERS.templates-known.json','c5f6432499a5e963a84b2a64d5171bc060ff4ff91ebf5da7e8b842249fd22d13')
params=json.loads(fetch(config['parameters']))
expected=copy.deepcopy(pending)
for role in ('boundary_source_root_review','writer_source_root_review'):
 check(role+' pending in frozen component',expected['descriptors'][role]['sha256']is None)
 expected['descriptors'][role]['sha256']=params['descriptors'][role]['sha256']
check('only two actual source-root SHA fields resolved',params==expected)
check('actual writer root fixed',params['descriptors']['writer_source_root_review']['sha256']=='767ba2be785339b5fe38163152edc40ce41408a9a19a539a97f8ac9a5ab9566e')
ns=source_scope(adapter)
correction_source=fetch(config['correction_generator']);correction_scope=source_scope(correction_source)
correction_parameters=json.loads(fetch(config['correction_parameters']))
check('correction selects exact original candidate and actual root',correction_parameters['candidate']==config['literal_candidates']['confirm-boundary.py']and correction_parameters['driver_root_review']==params['descriptors']['boundary_source_root_review']and all(correction_parameters[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
check('eleven exact role descriptors',len(params['descriptors'])==11 and set(params['descriptors'])==set(ns['PATHS']))
reject('unresolved root parameters rejected',lambda:ns['validate_parameters'](pending))
check('actual concrete parameters accepted',ns['validate_parameters'](params)==params)
records={role:json.loads(fetch(row))for role,row in params['descriptors'].items()}
root=records['boundary_source_root_review'];rootsha=params['descriptors']['boundary_source_root_review']['sha256']
check('actual root review source-only pass',root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['execution_authorization']is False)
check('same actual capture and scan',records['capture_actual_acceptance']['actual_full_preparation_accepted']is True and records['absence_actual_acceptance']['full_actual_collection_verified']is True)
check('same preparation descriptor',records['capture_actual_acceptance']['preparation_result']==params['descriptors']['preparation_result'])
prepared=records['preparation_result']
check('eleven completed jobs and exact585/59 union retained',len(prepared['history']['jobs'])==11 and len(prepared['leaders'])==585 and len(prepared['required_absent_pids'])==59)
for role in ('capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 check(role+' actual source clearance passed',records[role]['source_review_passed']is True and records[role]['blocking_findings']==[])
common={
 'persistent-string-promotion-final-boundary-review-source-v5':'persistent-string-promotion-final-boundary-review-source-v6',
 'persistent-string-promotion-final-boundary-review-root-launch-v7':'persistent-string-promotion-final-boundary-review-root-launch-v8',
 'persistent-string-promotion-final-boundary-review-root-capsule-v7.json':'persistent-string-promotion-final-boundary-review-root-capsule-v8.json',
 'persistent-string-promotion-final-boundary-review-v7':'persistent-string-promotion-final-boundary-review-v8',
 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json',
 '550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8':params['descriptors']['command_template']['sha256']}
issuer_map={**common,
 'persistent-string-promotion-final-boundary-review-root-source-review-v5.json':'persistent-string-promotion-final-boundary-review-root-source-review-v6.json',
 'persistent-string-promotion-gate-materialization-root-source-review-v4.json':'persistent-string-promotion-gate-materialization-root-source-review-v5.json',
 'persistent-string-promotion-gate-materialization-v7':'persistent-string-promotion-gate-materialization-v8',
 'persistent-string-promotion-gate-materialization-root-request-v7.json':'persistent-string-promotion-gate-materialization-root-request-v8.json',
 'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6':rootsha,
 '77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa':params['descriptors']['writer_source_root_review']['sha256'],
 '5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d':params['descriptors']['capsule_template']['sha256']}
confirmer_map={**common,'74028184f34a9db6e53e852cd8b263dc2c52707f175ecade1052c75ba03e23d3':params['descriptors']['terminal_contract']['sha256']}
texts={};outputs={}
for name,oldsha,mapping,count in [('issue-capsule.py','d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22',issuer_map,16),('confirm-boundary.py','c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8',confirmer_map,7)]:
 old=read(OLD/name,oldsha);intermediate=fetch(config['literal_candidates'][name]);new=fetch(config['final_candidates'][name]);placed=read(OUT/name,sha(new))
 check(name+' candidate equals placed source',new==placed)
 rendered,_=ns['transform'](name,old,params)
 check(name+' exact frozen literal adapter reproduction',rendered==intermediate)
 before=ast.parse(old);after=ast.parse(intermediate);hits=[]
 class Project(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str and node.value in mapping:hits.append(node.value);node.value=mapping[node.value]
   return node
 expected_ast=Project().visit(copy.deepcopy(before))
 check(name+' independent exact string projection',ast.dump(expected_ast,include_attributes=False)==ast.dump(after,include_attributes=False)and len(hits)==count and set(hits)==set(mapping))
 check(name+' literal-stage all helper bytes unchanged',defs(old)==defs(intermediate))
 if name=='issue-capsule.py':check('issuer has no correction beyond sixteen strings',new==intermediate and len(defs(new))==6)
 else:
  patched,_=correction_scope['patch'](intermediate)
  check('exact bounded correction source reproduces concrete confirmer',patched==new)
  old_raw=defs(intermediate)['raw'];new_raw=defs(new)['raw']
  old_expr='p.stat().st_size<=64*2**20'
  expected_raw=old_raw.replace(old_expr,"p.stat().st_size<=(128*2**20 if p==A/'physical-capture.json' else 64*2**20)")
  check('raw bound replaced exactly once',old_raw.count(old_expr)==1 and ast.dump(ast.parse(expected_raw),include_attributes=False)==ast.dump(ast.parse(new_raw),include_attributes=False))
  old_tree=ast.parse(intermediate);new_tree=ast.parse(new)
  old_node=next(n for n in old_tree.body if isinstance(n,ast.FunctionDef)and n.name=='raw')
  new_node=next(n for n in new_tree.body if isinstance(n,ast.FunctionDef)and n.name=='raw')
  old_tree.body[old_tree.body.index(old_node)]=new_node
  check('confirmer entire other AST unchanged after exact raw comparator',ast.dump(old_tree,include_attributes=False)==ast.dump(new_tree,include_attributes=False))
  check('other four confirmer helper bytes unchanged',{k:v for k,v in defs(intermediate).items()if k!='raw'}=={k:v for k,v in defs(new).items()if k!='raw'}and len(defs(new))==5)
  check('confirmer byte replacement confined to raw definition',intermediate.decode().replace(old_raw,new_raw,1)==new.decode())
 outputs[name]={'candidate':config['final_candidates'][name],'runtime':{'path':str(OUT/name),'sha256':sha(new)}};texts[name]=new.decode()
issuer=texts['issue-capsule.py'];confirmer=texts['confirm-boundary.py']
tree=ast.parse(issuer)
bound=next(n.test for n in tree.body if isinstance(n,ast.Assert)and ast.unparse(n.test)=='len(pins) + 2 <= 16384 and total < 2 * 2 ** 30')
for count,total,ok in [(16381,2*2**30-1,True),(16382,2*2**30-1,True),(16383,2*2**30-1,False),(16382,2*2**30,False)]:
 check('unchanged reserved slots/aggregate cap '+str((count,total)),eval(compile(ast.Expression(bound),'<finite expression>','eval'),{'pins':[None]*count,'total':total})is ok)
check('unchanged finite folder and leaf size bounds','children=sorted(folder.iterdir());assert len(children)<=32'in issuer and 's.st_size<=256*2**20'in issuer)
check('unchanged issuer metadata limit','p.stat().st_size<=64*2**20'in issuer)
check('unchanged exclusive durable output','with p.open(\'xb\')as f:f.write(raw);f.flush();os.fsync(f.fileno())'in issuer)
check('same accepted binding and prepared maps',"for p,d in binding['input_refs'].items():add(p,d)"in issuer and "for p,d in prepared['complete_input_refs'].items():add(p,d)"in issuer)
check('all six future exclusions unchanged except retry paths',"excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json'),str(E/'persistent-string-promotion-final-boundary-review-v8'),str(E/'persistent-string-promotion-gate-materialization-v8'),str(C/'persistent-string-promotion-gate-materialization-root-request-v8.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json'),str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')]"in issuer)
check('strict terminal and complete journal checks conserved',all(s in confirmer for s in ("'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'","ns['validate_collection'](adapted,argv,outcome)","same(report['checked_files'],pins)","same(physical['input_refs'],pins)","physical['two_complete_independently_opened_reads']is True","same(closure['leaf_identities'],physical['leaf_identities'])")))
check('same exact dispatch and actual terminal anchors',all(s in confirmer for s in ('--collection-sha256','--outcome-sha256','--capsule-sha256','len(argv)==9 and argv[-1]is None')))
# Execute only extracted raw against finite virtual metadata, never a real file.
virtual={};read_calls=[]
class VirtualPath:
 def __init__(self,value):self.value=str(value.value if isinstance(value,VirtualPath)else value)
 def __str__(self):return self.value
 def __truediv__(self,other):return VirtualPath(self.value+'/'+other)
 def __eq__(self,other):return isinstance(other,VirtualPath)and self.value==other.value
 def stat(self):return SimpleNamespace(st_size=virtual[self.value]['size'])
 def read_bytes(self):read_calls.append(self.value);return virtual[self.value]['bytes']
raw_scope=selected(confirmer.encode(),{'raw'},{'Path':VirtualPath,'A':VirtualPath(str(A)),'hashlib':hashlib,'checked':{}})
small=b'fictional metadata bytes';smallsha=sha(small);target=str(A/'physical-capture.json')
cases=[(target,64*2**20,True),(target,64*2**20+1,True),(target,128*2**20,True),(target,128*2**20+1,False),
 (str(A/'other.json'),64*2**20,True),(str(A/'other.json'),64*2**20+1,False),
 (str(E/'persistent-string-promotion-final-boundary-review-v7/physical-capture.json'),64*2**20+1,False),
 (str(A/'subdir/physical-capture.json'),64*2**20+1,False),
 (str(A)+'/../persistent-string-promotion-final-boundary-review-v8/physical-capture.json',64*2**20+1,False)]
for path,size,ok in cases:
 virtual[path]={'size':size,'bytes':small};read_calls.clear();raw_scope['checked'].clear()
 if ok:
  check('exact raw metadata path/bound accepts '+str((path,size)),raw_scope['raw'](path,smallsha)==small and read_calls==[path]and raw_scope['checked']=={path:smallsha})
 else:
  reject('exact raw metadata path/bound refuses '+str((path,size)),lambda path=path:raw_scope['raw'](path,smallsha));check('refusal occurs before read '+str((path,size)),not read_calls and not raw_scope['checked'])
virtual[target]={'size':128*2**20,'bytes':small};raw_scope['checked'].clear()
reject('target metadata digest mismatch still rejected',lambda:raw_scope['raw'](target,'0'*64));check('bad digest never enters checked map',not raw_scope['checked'])
# Require all actual issued-root implementation pins without modifying that map.
drivers={}
for version in (5,6):
 p=E/('persistent-string-promotion-final-boundary-review-source-v%d'%version)/'review.py';raw=read(p)
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign)]
 scope={'Path':Path};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<driver constants only>','exec'),scope)
 selected(raw,{'need','source_clearance'},scope);drivers[version]=(p,raw,scope)
check('source_clearance exact function unchanged',defs(drivers[5][1])['source_clearance']==defs(drivers[6][1])['source_clearance'])
builder_path,builder_sha=drivers[6][2]['SOURCES']['builder'];builder=read(builder_path,builder_sha)
false_scope=selected(builder,{'require','false'},{'FALSE':{'proof_acceptance':False,'full_port_complete':False}})
modules={'builder':false_scope}
oldroot=doc(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json','bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6')
oldcapsule=doc(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json','ef9d2e65f79bac7ac216d0d6b2aba9c75e58a03ca9c265fa90455d71dac1ac6e')
oldscope=drivers[5][2]
reject('exact previously issued root map reproduces old refusal',lambda:oldscope['source_clearance'](oldroot,sha(drivers[5][1]),oldcapsule['input_refs'],modules),'source clearance omits exact implementation')
scope=drivers[6][2];required={str(scope['SELF']):sha(drivers[6][1]),**{str(p):d for p,d in scope['SOURCES'].values()},**scope['BOOTSTRAP_SOURCES']}
check('exact mandatory implementation map has fifteen pins',len(required)==15)
check('actual issued root includes all fifteen with no inserted pins',all(root['checked_files'].get(p)==d for p,d in required.items()))
for p,d in required.items():read(p,d)
root_before=copy.deepcopy(root)
scope['source_clearance'](root,sha(drivers[6][1]),dict(root['checked_files']),modules)
check('unchanged source_clearance passes actual issued map unmodified',root==root_before)
for p in required:
 bad=copy.deepcopy(root);del bad['checked_files'][p]
 reject('missing exact implementation refuses '+p,lambda bad=bad:scope['source_clearance'](bad,sha(drivers[6][1]),dict(root['checked_files']),modules),'source clearance omits exact implementation')
inclusion=selected(issuer.encode(),{'add','include_review'},{'pins':{},'doc':lambda p,d:root})
inclusion['include_review']('fictional issued root selector',rootsha)
check('unchanged include_review preserves entire actual root closure',inclusion['pins']==root['checked_files'])
first=next(iter(root['checked_files']));reject('conflicting map digest refuses',lambda:inclusion['add'](first,'0'*64 if root['checked_files'][first]!='0'*64 else '1'*64))
for p,d in root['checked_files'].items():read(p,d)
check('root context includes actual retained refusal and independent accountability',root['checked_files'].get(str(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'))=='f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'and root['checked_files'].get(str(C/'persistent-string-promotion-boundary-v7-refusal-independent-review-v1.json'))=='c12200520ad8ef398e2ca381baf32b02a75034661f87c11e162e6acc64f8f39d')
folders=[]
for name in ('persistent-string-promotion-boundary-preparation-root-launch-v9','persistent-string-promotion-final-absence-root-launch-v7'):
 folder=E/name;children=sorted(folder.iterdir());check(name+' exact folder bound',len(children)<=32 and all(p.is_file()and not p.is_symlink()for p in children));folders.append({'path':str(folder),'count':len(children),'entry_names':[p.name for p in children]})
capsule=copy.deepcopy(records['capsule_template'])
for role in ('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence'):
 row=capsule[role];read(row['path'],row['sha256']);capsule[role]={'path':row['path'],'sha256':checked[row['path']]}
check('template root descriptor joins actual issued root',capsule['root_source_review']==params['descriptors']['boundary_source_root_review'])
check('template source joins mandatory root implementation map',required.get(capsule['source']['path'])==capsule['source']['sha256'])
check('template exact accepted capture and absence joins',capsule['original_preparation']==params['descriptors']['preparation_result']and capsule['preparation_collection']==records['capture_actual_acceptance']['tool_terminal_collection']and capsule['scan_collection']==records['absence_actual_acceptance']['tool_terminal_collection']and capsule['final_absence']==records['absence_actual_acceptance']['final_absence'])
check('future actual capsule/request/output remain unissued',not(C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json').exists()and not(OUT/'command-request.json').exists()and not A.exists())
read(__file__)
report={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_review_v8','reviewer':'independent_v11_source_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'selected_sources':outputs,'configuration':{'path':args.configuration_path,'sha256':args.configuration_sha256},'driver_root_source_review':params['descriptors']['boundary_source_root_review'],'all_actual_driver_root_context_declarations_included_without_payload_dereference':True,'actual_driver_root_required_implementation_count':len(required),'actual_driver_root_checked_file_count':len(root['checked_files']),'actual_source_clearance_passed_on_unmodified_issued_map':True,'old_issued_root_source_clearance_refusal_reproduced':True,'finite_control_folder_observations':folders,'issuer_string_occurrences':16,'issuer_count_literal_changes':0,'confirmer_string_occurrences':7,'confirmer_only_changed_function':'raw','confirmer_exception_exact_path':target,'confirmer_exception_bytes':128*2**20,'all_other_metadata_bound_bytes':64*2**20,'six_issuer_and_four_other_confirmer_helper_bytes_unchanged':True,'source_generation_only':True,'target_top_level_imported_or_executed':False,'payload_references_dereferenced':False,'actual_capsule_or_command_request_created':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'review.json',report)
print(json.dumps({'review_sha256':sha((O/'review.json').read_bytes()),'checks':len(checks),'files':len(checked),'source_review_passed':True,'full_port_complete':False},sort_keys=True))
