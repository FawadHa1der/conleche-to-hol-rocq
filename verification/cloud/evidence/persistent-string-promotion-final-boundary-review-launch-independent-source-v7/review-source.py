"""Independent finite source review. No target top-level code or payload reads."""
import argparse,ast,copy,datetime,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v7'
OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v6'
OUT=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'
O=Path(__file__).parent;checked={};checks=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20
 b=p.read_bytes();d=digest(b);assert h is None or h==d,(str(p),d,h);checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def check(label,value):
 assert value,label;checks.append(label)
def reject(label,call):
 try:call()
 except (ValueError,AssertionError,TypeError,KeyError):checks.append(label)
 else:raise AssertionError('unexpected acceptance: '+label)
def defs(raw):
 return {n.name:ast.get_source_segment(raw.decode(),n)for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def save(p,v):
 with p.open('x')as f:json.dump(v,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
parser=argparse.ArgumentParser();parser.add_argument('--manifest-path',required=True);parser.add_argument('--manifest-sha',required=True);parser.add_argument('--freeze-path',required=True);parser.add_argument('--freeze-sha',required=True);args=parser.parse_args()
for p in (args.manifest_path,args.freeze_path):assert Path(p).parent==H
component=doc(H/'component-manifest.json','392c0e767790ea030565e5cca771319bfadd7bd3570e64670fe2501cb6c6553d')
cf=doc(H/'component-freeze.json','472501c818a497740cd70b72fdca3fa50891236408636e2db058c54811140bea')
check('frozen component has exact eleven files',component['file_count']==len(component['files'])==11)
for p,h in component['files'].items():read(p,h)
check('component freeze selects exact manifest',cf['manifest']=={'path':str(H/'component-manifest.json'),'sha256':checked[str(H/'component-manifest.json')]})
final=doc(args.manifest_path,args.manifest_sha);freeze=doc(args.freeze_path,args.freeze_sha)
for p,h in final['files'].items():read(p,h)
check('final freeze selects final exact manifest',freeze['manifest']=={'path':args.manifest_path,'sha256':args.manifest_sha})
source=read(H/'adapt.py','35d893b777421c03ac86171ec14a2c84cd0a4b63ed8ce2aebaba57e886cc2134')
pending=doc(H/'PARAMETERS.pending.json','a2238cd760f1ac82629bd067491966f9e774ee10ad41957a71c9d50f45171758')
params=doc(H/'PARAMETERS.resolved.json','a4ab767f6b6c75171faaa151fb9fb3c3bf436c13671815aaa0c9997ad4e84acb')
rootsha='bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6'
expected=copy.deepcopy(pending);expected['descriptors']['boundary_source_root_review']['sha256']=rootsha
check('only pending driver-root SHA changed',params==expected and pending['descriptors']['boundary_source_root_review']['sha256']is None)
check('all source authority flags remain false',all(params[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
ns={'__name__':'independent_source_definition_selection','__file__':str(H/'adapt.py')}
nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef))]
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<adapter definitions only>','exec'),ns)
check('eleven exact role descriptors',len(params['descriptors'])==11 and set(params['descriptors'])==set(ns['REFERENCES']))
reject('unresolved driver root rejected',lambda:ns['validate_parameters'](pending))
bad=copy.deepcopy(params);bad['descriptors']['boundary_source_root_review']['sha256']=True
reject('boolean root digest rejected',lambda:ns['validate_parameters'](bad))
bad=copy.deepcopy(params);bad['descriptors']['boundary_source_root_review']['path']=str(C/'unexpected-review.json')
reject('different driver root path rejected',lambda:ns['validate_parameters'](bad))
check('actual concrete parameters accepted without target execution',ns['validate_parameters'](params)==params)
records={}
for role,row in params['descriptors'].items():records[role]=doc(row['path'],row['sha256'])
root=records['boundary_source_root_review']
check('real driver root clearance passed',root['source_review_passed']is True and root['blocking_findings']==[])
check('complete195 driver root context retained',len(root['checked_files'])==195)
check('real accepted capture and absence selected',records['capture_actual_acceptance']['actual_full_preparation_accepted']is True and records['absence_actual_acceptance']['full_actual_collection_verified']is True)
check('accepted prepared descriptor joins selected actual record',records['capture_actual_acceptance']['preparation_result']==params['descriptors']['preparation_result'])
check('accepted prepared complete union remains585/59',len(records['preparation_result']['leaders'])==585 and len(records['preparation_result']['required_absent_pids'])==59)
check('actual source clearances all passed',all(records[k]['source_review_passed']is True and records[k]['blocking_findings']==[]for k in ('capture_source_root_review','absence_source_root_review','writer_source_root_review')))
references={
 'binding':('persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac',E),
 'preparation_result':('persistent-string-promotion-boundary-bindings-v6/preparation-result.json','2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d',E),
 'capture_actual_acceptance':('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',C),
 'absence_actual_acceptance':('persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json','69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5',C),
 'boundary_source_root_review':('persistent-string-promotion-final-boundary-review-root-source-review-v4.json','eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec',C),
 'capture_source_root_review':('persistent-string-promotion-boundary-preparation-root-source-review-v7.json','491593abd5fd53c7ac7ef9af634e86a679de2d11883a7059304e22a513c29c83',C),
 'absence_source_root_review':('persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206',C),
 'writer_source_root_review':('persistent-string-promotion-gate-materialization-root-source-review-v3.json','8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',C)}
common={
 'persistent-string-promotion-final-boundary-review-source-v4':'persistent-string-promotion-final-boundary-review-source-v5',
 'persistent-string-promotion-final-boundary-review-root-launch-v6':'persistent-string-promotion-final-boundary-review-root-launch-v7',
 'persistent-string-promotion-final-boundary-review-root-capsule-v6.json':'persistent-string-promotion-final-boundary-review-root-capsule-v7.json',
 'persistent-string-promotion-final-boundary-review-v6':'persistent-string-promotion-final-boundary-review-v7',
 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json',
 '3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589':params['descriptors']['command_template']['sha256']}
issuer_map={**common,
 'persistent-string-promotion-boundary-preparation-root-launch-v8':'persistent-string-promotion-boundary-preparation-root-launch-v9',
 'persistent-string-promotion-final-absence-root-launch-v6':'persistent-string-promotion-final-absence-root-launch-v7',
 'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json':'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json',
 'persistent-string-promotion-gate-materialization-v6':'persistent-string-promotion-gate-materialization-v7',
 'persistent-string-promotion-gate-materialization-root-request-v6.json':'persistent-string-promotion-gate-materialization-root-request-v7.json',
 'd66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073':params['descriptors']['capsule_template']['sha256']}
for role,(oldpath,oldhash,base)in references.items():
 issuer_map[oldpath]=str(Path(params['descriptors'][role]['path']).relative_to(base));issuer_map[oldhash]=params['descriptors'][role]['sha256']
confirmer_map={**common,'89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c':params['descriptors']['terminal_contract']['sha256']}
outputs={};strings={};source_text={}
for name,oldsha,newsha,count,mapping in [('issue-capsule.py','68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536','d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22',6,issuer_map),('confirm-boundary.py','190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7','c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8',5,confirmer_map)]:
 old=read(OLD/name,oldsha);new=read(H/name.replace('.py','.candidate.py'),newsha);placed=read(OUT/name,newsha)
 check(name+' candidate equals placed runtime bytes',new==placed)
 rendered,conservation=ns['transform'](name,old,params)
 check(name+' exact unchanged adapter reproduction',rendered==new)
 check(name+' all helper function bytes preserved',defs(old)==defs(new)and len(defs(new))==count)
 before=ast.parse(old);after=ast.parse(new);changed=[]
 class Project(ast.NodeTransformer):
  def visit_Constant(self,node):
   if type(node.value)is str and node.value in mapping:changed.append(('string',node.value));node.value=mapping[node.value]
   elif name=='issue-capsule.py'and type(node.value)is int and node.value==8192:changed.append(('integer',node.value));node.value=16384
   return node
 expected=Project().visit(copy.deepcopy(before))
 check(name+' independent allowed-constant projection preserves all other AST',ast.dump(expected,include_attributes=False)==ast.dump(after,include_attributes=False))
 check(name+' exact string occurrence count',sum(k=='string'for k,_ in changed)==(32 if count==6 else 7))
 check(name+' exact count literal scope',sum(k=='integer'for k,_ in changed)==(1 if count==6 else 0))
 check(name+' every independently required string binding used',set(v for k,v in changed if k=='string')==set(mapping))
 outputs[name]={'candidate':{'path':str(H/name.replace('.py','.candidate.py')),'sha256':newsha},'runtime':{'path':str(OUT/name),'sha256':newsha}};source_text[name]=new.decode()
issuer=source_text['issue-capsule.py'];confirmer=source_text['confirm-boundary.py'];tree=ast.parse(issuer)
assertions=[n for n in tree.body if isinstance(n,ast.Assert)]
count_assert=next(n for n in assertions if ast.unparse(n.test)=='len(pins) + 2 <= 16384 and total < 2 * 2 ** 30')
for count,total,ok in [(16381,2*2**30-1,True),(16382,2*2**30-1,True),(16383,2*2**30-1,False),(16382,2*2**30,False)]:
 value=eval(compile(ast.Expression(count_assert.test),'<isolated unchanged count/byte expression>','eval'),{'pins':[None]*count,'total':total})
 check('two reserved slots and strict byte bound '+str(count)+'/'+str(total),value is ok)
check('finite folder32 predicate unchanged','children=sorted(folder.iterdir());assert len(children)<=32'in issuer)
check('leaf256MiB and metadata64MiB predicates unchanged','s.st_size<=256*2**20'in issuer and 'p.stat().st_size<=64*2**20'in issuer and 'p.stat().st_size<=64*2**20'in confirmer)
check('same exclusive durable issuance','with p.open(\'xb\')as f:f.write(raw);f.flush();os.fsync(f.fileno())'in issuer)
check('all six future output exclusions retained',"excluded=[str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json'),str(E/'persistent-string-promotion-final-boundary-review-v7'),str(E/'persistent-string-promotion-gate-materialization-v7'),str(C/'persistent-string-promotion-gate-materialization-root-request-v7.json'),str(C/'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json'),str(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json')]"in issuer)
check('complete nested checked-map closure has no filter',"for path,digest in v['checked_files'].items():add(path,digest)"in issuer)
check('original binding and prepared maps preserved',"for p,d in binding['input_refs'].items():add(p,d)"in issuer and "for p,d in prepared['complete_input_refs'].items():add(p,d)"in issuer)
check('strict unchanged terminal validator selected',"'35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'"in confirmer and "ns['validate_collection'](adapted,argv,outcome)"in confirmer)
check('three mandatory actual terminal hashes retained',all(s in confirmer for s in ('--collection-sha256','--outcome-sha256','--capsule-sha256')))
check('complete physical journal and metadata confirmations retained',all(s in confirmer for s in ("same(report['checked_files'],pins)","same(physical['input_refs'],pins)","physical['two_complete_independently_opened_reads']is True","same(closure['leaf_identities'],physical['leaf_identities'])")))
check('exact nine argument boundary dispatch retained',"len(argv)==9 and argv[-1]is None"in issuer and "len(argv)==9 and argv[-1]is None"in confirmer)
selected=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in ('add','include_review')]
mock={'pins':{},'doc':lambda p,d:root};exec(compile(ast.Module(body=selected,type_ignores=[]),'<only inherited pure map helpers>','exec'),mock)
mock['include_review']('fictional-root',rootsha)
check('all195 actual root checked declarations included without leaf dereference',mock['pins']==root['checked_files'])
first=next(iter(root['checked_files']));reject('digest conflict still refuses',lambda:mock['add'](first,'0'*64 if root['checked_files'][first]!='0'*64 else '1'*64))
folders=[]
for name in ('persistent-string-promotion-boundary-preparation-root-launch-v9','persistent-string-promotion-final-absence-root-launch-v7'):
 folder=E/name;children=sorted(folder.iterdir());check(name+' current metadata folder finite and ordinary files',len(children)<=32 and all(p.is_file()and not p.is_symlink()for p in children));folders.append({'path':str(folder),'count':len(children),'entry_names':[p.name for p in children]})
capsule=copy.deepcopy(records['capsule_template']);capture=records['capture_actual_acceptance'];absence=records['absence_actual_acceptance']
template_roles=('source','root_source_review','original_binding','original_preparation','preparation_collection','preparation_outcome','scan_activation','scan_collection','scan_outcome','scan_raw','final_absence')
for role in template_roles:
 row=capsule[role];read(row['path'],row['sha256']);capsule[role]={'path':row['path'],'sha256':checked[row['path']]}
check('template root source hash joins concrete reviewed root',capsule['root_source_review']==params['descriptors']['boundary_source_root_review'])
check('template driver source present in complete root checked map',root['checked_files'].get(capsule['source']['path'])==capsule['source']['sha256'])
check('template actual preparation and collection joins',capsule['original_preparation']==params['descriptors']['preparation_result']and capsule['preparation_collection']==capture['tool_terminal_collection'])
check('template actual scan collection and finalabsence joins',capsule['scan_collection']==absence['tool_terminal_collection']and capsule['final_absence']==absence['final_absence'])
check('fixed future output paths remain unissued',not(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json').exists()and not(OUT/'command-request.json').exists())
read(__file__)
report={'schema':'persistent_string_promotion_final_boundary_review_launch_independent_source_review_v7','reviewer':'independent_v11_source_resume','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':checked,'check_count':len(checks),'checks':checks,'selected_sources':outputs,'component_manifest':{'path':str(H/'component-manifest.json'),'sha256':checked[str(H/'component-manifest.json')]},'final_manifest':{'path':args.manifest_path,'sha256':args.manifest_sha},'final_freeze':{'path':args.freeze_path,'sha256':args.freeze_sha},'driver_root_source_review':params['descriptors']['boundary_source_root_review'],'all195_driver_root_context_declarations_included_without_leaf_dereference':True,'finite_control_folder_observations':folders,'issuer_string_occurrences':32,'issuer_count_literal_changes':1,'confirmer_string_occurrences':7,'all_six_and_five_helper_definition_bytes_unchanged':True,'source_generation_only':True,'target_top_level_imported_or_executed':False,'payload_references_dereferenced':False,'actual_capsule_or_command_request_created':False,'current_process_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
save(O/'review.json',report)
print(json.dumps({'review_sha256':digest((O/'review.json').read_bytes()),'checks':len(checks),'files':len(checked),'source_review_passed':True,'full_port_complete':False},sort_keys=True))
