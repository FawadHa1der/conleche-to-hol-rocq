"""Direct source-only V7 adaptation of frozen V6 issuer/confirmer.

No issuer/confirmer module is imported or executed. Pending root pins are accepted
only in the inert parameter template; source emission requires concrete SHA256s.
"""
import argparse,ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v7'
OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v6'
FUTURE=E/'persistent-string-promotion-final-boundary-review-root-launch-v7'
DRIVER=E/'persistent-string-promotion-final-boundary-review-source-v5'
BASELINES={'issue-capsule.py':'68943a9bfdc26e3905b486807c6ec5878e0da024bdb4efd8ef140bdbf9fb2536','confirm-boundary.py':'190e557617265527886b33d9cbb93a8a1cb075010fcb44828224a098209119c7'}
REFERENCES={
 'binding':('persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json','901088aa25be4a5260e53135d94b3afce3f78208e9354c1b53ae51fff488e5ac',E/'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json'),
 'preparation_result':('persistent-string-promotion-boundary-bindings-v6/preparation-result.json','2ddfd6407c5295ea7f1a729f906b8ca6d0e6dc5d4b54f374ac92f8ae480c412d',E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json'),
 'capture_actual_acceptance':('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json','b0855bf10f00e5787264921cbf4f040e18da320ae973ebc09008d8621c3b449a',C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json'),
 'absence_actual_acceptance':('persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json','69bbd7496a05e1644683f9c495f072702bb69c8ad77a8d526a084ab9085feab5',C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json'),
 'boundary_source_root_review':('persistent-string-promotion-final-boundary-review-root-source-review-v4.json','eed9a421ee30230263612a81de0dedb7300349686ae2c82ec4eb16318ce4a3ec',C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json'),
 'capture_source_root_review':('persistent-string-promotion-boundary-preparation-root-source-review-v7.json','491593abd5fd53c7ac7ef9af634e86a679de2d11883a7059304e22a513c29c83',C/'persistent-string-promotion-boundary-preparation-root-source-review-v8.json'),
 'absence_source_root_review':('persistent-string-promotion-final-absence-root-source-review-v5.json','f290e12958238a7338126ba2ed887b47edc79e0861d41fa8268ec7db4e098206',C/'persistent-string-promotion-final-absence-root-source-review-v6.json'),
 'writer_source_root_review':('persistent-string-promotion-gate-materialization-root-source-review-v3.json','8ade21c4ce0a0ca1e388a380dfdfb094e5630a64fcfe6acd125deddac2117157',C/'persistent-string-promotion-gate-materialization-root-source-review-v4.json'),
 'capsule_template':('capsule-template.json','d66e9a85f84109e8f0651d0e69d0be1d315135de94e5d7f2fa16c4022fd38073',DRIVER/'capsule-template.json'),
 'command_template':('command-template.json','3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589',DRIVER/'command-template.json'),
 'terminal_contract':('terminal-collection-contract.json','89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c',DRIVER/'terminal-collection-contract.json')}
KNOWN={
 'binding':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448',
 'preparation_result':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09',
 'capture_actual_acceptance':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1',
 'absence_actual_acceptance':'8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702',
 'capture_source_root_review':'0027b415ac4bdb6e5ae9067019616e281df4fc5e51118fd730590f96b5eb81b3',
 'absence_source_root_review':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a',
 'writer_source_root_review':'77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa',
 'capsule_template':'5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d',
 'command_template':'550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8',
 'terminal_contract':'74028184f34a9db6e53e852cd8b263dc2c52707f175ecade1052c75ba03e23d3'}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
FIELDS={'schema','descriptors','absence_root_launch_directory',*FALSE}
def need(v,label):
 if not v:raise ValueError(label)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def encode(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p,h):return {'path':str(p),'sha256':h}
def descriptor(v,fixed=None):
 need(type(v)is dict and set(v)=={'path','sha256'},'exact descriptor')
 p=v['path'];h=v['sha256'];need(type(p)is str and p.startswith(str(C)+'/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(s not in ('','.','..','.env')and not s.endswith('.env')for s in p[1:].split('/')),'canonical finite control path')
 need(fixed is None or p==str(fixed),'exact fixed control path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'concrete full SHA256 required')
 return v
def validate_parameters(value):
 need(type(value)is dict and set(value)==FIELDS,'closed parameters')
 need(value['schema']=='persistent_string_promotion_boundary_root_launch_v7_source_parameters_v1','V7 parameter schema')
 need(all(value[k]is False for k in FALSE),'inert source parameters')
 refs=value['descriptors'];need(type(refs)is dict and set(refs)==set(REFERENCES),'exact eleven reference roles')
 for key,(_,_,path)in REFERENCES.items():
  descriptor(refs[key],path)
  if key in KNOWN:need(refs[key]['sha256']==KNOWN[key],'exact existing concrete control pin '+key)
 need(value['absence_root_launch_directory']==str(E/'persistent-string-promotion-final-absence-root-launch-v7'),'exact fresh absence launch directory')
 return value
def replacements(name,parameters):
 validate_parameters(parameters);refs=parameters['descriptors']
 values={
  'persistent-string-promotion-final-boundary-review-source-v4':DRIVER.name,
  'persistent-string-promotion-final-boundary-review-root-launch-v6':FUTURE.name,
  'persistent-string-promotion-final-boundary-review-root-capsule-v6.json':'persistent-string-promotion-final-boundary-review-root-capsule-v7.json',
  'persistent-string-promotion-final-boundary-review-v6':'persistent-string-promotion-final-boundary-review-v7',
  'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json',
  REFERENCES['command_template'][1]:refs['command_template']['sha256']}
 if name=='confirm-boundary.py':
  values[REFERENCES['terminal_contract'][1]]=refs['terminal_contract']['sha256'];return values
 need(name=='issue-capsule.py','closed source name')
 values.update({
  'persistent-string-promotion-boundary-preparation-root-launch-v8':'persistent-string-promotion-boundary-preparation-root-launch-v9',
  'persistent-string-promotion-final-absence-root-launch-v6':Path(parameters['absence_root_launch_directory']).name,
  'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json':'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json',
  'persistent-string-promotion-gate-materialization-v6':'persistent-string-promotion-gate-materialization-v7',
  'persistent-string-promotion-gate-materialization-root-request-v6.json':'persistent-string-promotion-gate-materialization-root-request-v7.json'})
 for key,(oldpath,oldhash,_)in REFERENCES.items():
  if key=='terminal_contract':continue
  values[oldhash]=refs[key]['sha256']
  if key not in ('command_template','capsule_template'):
   base=E if key in ('binding','preparation_result')else C
   values[oldpath]=str(Path(refs[key]['path']).relative_to(base))
 return values
def definitions(tree,raw):
 lines=raw.splitlines(keepends=True)
 return {n.name:(ast.dump(n,include_attributes=False),b''.join(lines[n.lineno-1:n.end_lineno]))for n in tree.body if isinstance(n,ast.FunctionDef)}
def transform(name,raw,parameters):
 need(name in BASELINES and sha(raw)==BASELINES[name],'exact frozen V6 baseline')
 values=replacements(name,parameters);before=ast.parse(raw);offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[];hits={v:0 for v in values};count_nodes=[]
 for n in ast.walk(before):
  if isinstance(n,ast.Constant)and type(n.value)is str and n.value in values:
   hits[n.value]+=1;edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,repr(values[n.value]).encode(),{'kind':'string','line':n.lineno,'before':n.value,'after':values[n.value]}))
  if isinstance(n,ast.Constant)and type(n.value)is int and n.value==8192:count_nodes.append(n)
 need(all(hits.values()),'every exact string substitution occurs')
 string_count=len(edits);need(string_count==(32 if name=='issue-capsule.py'else 7),'exact string substitution count')
 need(len(count_nodes)==(1 if name=='issue-capsule.py'else 0),'exact count literal domain')
 for n in count_nodes:
  owner=[v for v in before.body if isinstance(v,ast.Assert)and n in list(ast.walk(v))]
  need(len(owner)==1 and ast.unparse(owner[0].test)=='len(pins) + 2 <= 8192 and total < 2 * 2 ** 30','only module-level two-slot reserve predicate')
  edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,b'16384',{'kind':'integer','line':n.lineno,'before':8192,'after':16384}))
 result=raw
 for start,end,replacement,_ in sorted(edits,reverse=True):result=result[:start]+replacement+result[end:]
 after=ast.parse(result)
 class Expected(ast.NodeTransformer):
  def visit_Constant(self,n):
   if type(n.value)is str and n.value in values:n.value=values[n.value]
   elif name=='issue-capsule.py'and type(n.value)is int and n.value==8192:n.value=16384
   return n
 need(ast.dump(Expected().visit(copy.deepcopy(before)),include_attributes=False)==ast.dump(after,include_attributes=False),'all remaining AST unchanged')
 olddefs=definitions(before,raw);newdefs=definitions(after,result)
 need(olddefs==newdefs and len(olddefs)==(6 if name=='issue-capsule.py'else 5),'all helper bytes and AST unchanged')
 compile(result,'<inert V7 source candidate>','exec',dont_inherit=True,optimize=0)
 report={'schema':'persistent_string_promotion_boundary_root_launch_v7_source_conservation_v1','baseline':ref(OLD/name,BASELINES[name]),'future_runtime_path':str(FUTURE/name),'string_literal_count':string_count,'count_literal_changes':len(count_nodes),'unchanged_functions':list(olddefs),'all_function_bytes_and_AST_unchanged':True,'all_other_AST_unchanged':True,'changes':[d for _,_,_,d in sorted(edits)],'root_issuance_or_confirmation_executed':False,**FALSE}
 return result,report
def read_source(p,expected):
 p=Path(p);s=p.lstat();need(p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20,'bounded canonical source metadata')
 raw=p.read_bytes();z=p.lstat();need((s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and sha(raw)==expected,'stable exact source metadata')
 return raw
def main():
 p=argparse.ArgumentParser();p.add_argument('--parameters-path',required=True);p.add_argument('--parameters-sha256',required=True);args=p.parse_args()
 pr=descriptor(ref(args.parameters_path,args.parameters_sha256));need(Path(pr['path']).parent==H,'owned concrete parameters')
 parameters=json.loads(read_source(pr['path'],pr['sha256']));validate_parameters(parameters)
 files={};reports={}
 for name,h in BASELINES.items():
  raw,report=transform(name,read_source(OLD/name,h),parameters);candidate=name.replace('.py','.candidate.py');files[candidate]=raw;reports[name]=report;files[name.replace('.py','.conservation.json')]=encode(report)
 generation={'schema':'persistent_string_promotion_boundary_root_launch_v7_source_generation_v1','parameters':pr,'generator':ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),'files':{str(H/n):sha(b)for n,b in files.items()},'external_control_descriptors_bound_without_dereferencing':parameters['descriptors'],'root_issuance_or_confirmation_executed':False,'actual_capsule_or_request_created':False,'current_process_absence_observed':False,**FALSE}
 files['source-generation.json']=encode(generation)
 for name in files:need(not(H/name).exists()and not(H/name).is_symlink(),'exclusive candidate output')
 for name,raw in files.items():
  with(H/name).open('xb')as f:f.write(raw)
 print(json.dumps(generation,sort_keys=True))
if __name__=='__main__':main()
