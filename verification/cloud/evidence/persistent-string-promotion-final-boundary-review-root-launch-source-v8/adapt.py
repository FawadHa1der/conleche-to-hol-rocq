"""Direct source-only V8 retry adaptation of frozen V7 launch helpers.

Exactly16 issuer and7 confirmer string occurrences change. No function,
count/byte bound, validator, or runtime operation changes. Never execute targets.
"""
import argparse,ast,copy,hashlib,json,re,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v8';OLD=E/'persistent-string-promotion-final-boundary-review-root-launch-v7';FUTURE=E/'persistent-string-promotion-final-boundary-review-root-launch-v8';DRIVER=E/'persistent-string-promotion-final-boundary-review-source-v6'
BASELINES={'issue-capsule.py':'d660c63f7406089f285ed070e5b63781d21bd4f9ff474e3862238bc4b0d35e22','confirm-boundary.py':'c9ee106db2d8807a21519c892d885a51051745293d23070825fe95e1e2701ce8'}
PATHS={
 'binding':E/'persistent-string-promotion-boundary-selection-v9-draft/boundary-bindings.draft.json',
 'preparation_result':E/'persistent-string-promotion-boundary-bindings-v7/preparation-result.json',
 'capture_actual_acceptance':C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v7.json',
 'absence_actual_acceptance':C/'persistent-string-promotion-final-absence-root-actual-terminal-review-v4.json',
 'boundary_source_root_review':C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json',
 'capture_source_root_review':C/'persistent-string-promotion-boundary-preparation-root-source-review-v8.json',
 'absence_source_root_review':C/'persistent-string-promotion-final-absence-root-source-review-v6.json',
 'writer_source_root_review':C/'persistent-string-promotion-gate-materialization-root-source-review-v5.json',
 'capsule_template':DRIVER/'capsule-template.json','command_template':DRIVER/'command-template.json','terminal_contract':DRIVER/'terminal-collection-contract.json'}
KNOWN={
 'binding':'d875bcbf2c147a3a46d56ae32d0adefe74420822318807b63e8406d0728c1448',
 'preparation_result':'17c55c7691eb3e40f272f3ddd073c0bb3cecabbc3250f527e3c1d10c7a74dc09',
 'capture_actual_acceptance':'a2634904ebae164578a9bda4dcc2e1233d8fae5b1c33dc98ade8ba56fdcc5db1',
 'absence_actual_acceptance':'8a6372795924708bfe7b502ed7a10bf32b8b77f4610a204cd25e159128908702',
 'capture_source_root_review':'0027b415ac4bdb6e5ae9067019616e281df4fc5e51118fd730590f96b5eb81b3',
 'absence_source_root_review':'898cc35d82679aaffcc5a79a75dbc7ce1c89eb5143f41a9f50362ed14689fc3a'}
OLD_PINS={
 'boundary_source_root_review':'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6',
 'writer_source_root_review':'77fa577f7faf91b25215a5a897f5cc7dd82e15392caf75a16920d437c177d8fa',
 'capsule_template':'5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d',
 'command_template':'550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8',
 'terminal_contract':'74028184f34a9db6e53e852cd8b263dc2c52707f175ecade1052c75ba03e23d3'}
REFUSAL={'path':str(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'),'sha256':'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'}
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False};FIELDS={'schema','descriptors','absence_root_launch_directory',*FALSE}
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
 need(value['schema']=='persistent_string_promotion_boundary_root_launch_v8_source_parameters_v1','V8 parameter schema')
 need(all(value[k]is False for k in FALSE),'inert source parameters')
 refs=value['descriptors'];need(type(refs)is dict and set(refs)==set(PATHS),'exact eleven reference roles')
 for key,path in PATHS.items():
  descriptor(refs[key],path)
  if key in KNOWN:need(refs[key]['sha256']==KNOWN[key],'accepted unchanged control pin '+key)
 need(value['absence_root_launch_directory']==str(E/'persistent-string-promotion-final-absence-root-launch-v7'),'accepted absence launch unchanged')
 return value
def replacements(name,parameters):
 validate_parameters(parameters);refs=parameters['descriptors']
 values={
  'persistent-string-promotion-final-boundary-review-source-v5':DRIVER.name,
  'persistent-string-promotion-final-boundary-review-root-launch-v7':FUTURE.name,
  'persistent-string-promotion-final-boundary-review-root-capsule-v7.json':'persistent-string-promotion-final-boundary-review-root-capsule-v8.json',
  'persistent-string-promotion-final-boundary-review-v7':'persistent-string-promotion-final-boundary-review-v8',
  'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v7.json':'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v8.json',
  OLD_PINS['command_template']:refs['command_template']['sha256']}
 if name=='confirm-boundary.py':
  values[OLD_PINS['terminal_contract']]=refs['terminal_contract']['sha256'];return values
 need(name=='issue-capsule.py','closed source name')
 values.update({
  'persistent-string-promotion-final-boundary-review-root-source-review-v5.json':PATHS['boundary_source_root_review'].name,
  'persistent-string-promotion-gate-materialization-root-source-review-v4.json':PATHS['writer_source_root_review'].name,
  'persistent-string-promotion-gate-materialization-v7':'persistent-string-promotion-gate-materialization-v8',
  'persistent-string-promotion-gate-materialization-root-request-v7.json':'persistent-string-promotion-gate-materialization-root-request-v8.json'})
 for key in ('boundary_source_root_review','writer_source_root_review','capsule_template'):values[OLD_PINS[key]]=refs[key]['sha256']
 return values
def definitions(tree,raw):
 lines=raw.splitlines(keepends=True)
 return {n.name:(ast.dump(n,include_attributes=False),b''.join(lines[n.lineno-1:n.end_lineno]))for n in tree.body if isinstance(n,ast.FunctionDef)}
def transform(name,raw,parameters):
 need(name in BASELINES and sha(raw)==BASELINES[name],'exact frozen V7 baseline')
 values=replacements(name,parameters);before=ast.parse(raw);offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[];hits={v:0 for v in values}
 for n in ast.walk(before):
  if isinstance(n,ast.Constant)and type(n.value)is str and n.value in values:
   hits[n.value]+=1;edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,repr(values[n.value]).encode(),{'kind':'string','line':n.lineno,'before':n.value,'after':values[n.value]}))
 need(all(hits.values()),'every exact string substitution occurs')
 need(len(edits)==(16 if name=='issue-capsule.py'else 7),'exact minimal string substitution count')
 result=raw
 for start,end,replacement,_ in sorted(edits,reverse=True):result=result[:start]+replacement+result[end:]
 after=ast.parse(result)
 class Expected(ast.NodeTransformer):
  def visit_Constant(self,n):
   if type(n.value)is str and n.value in values:n.value=values[n.value]
   return n
 need(ast.dump(Expected().visit(copy.deepcopy(before)),include_attributes=False)==ast.dump(after,include_attributes=False),'all remaining AST unchanged')
 olddefs=definitions(before,raw);newdefs=definitions(after,result)
 need(olddefs==newdefs and len(olddefs)==(6 if name=='issue-capsule.py'else 5),'all helper bytes and AST unchanged')
 integers=lambda t:[(type(n.value).__name__,n.value)for n in ast.walk(t)if isinstance(n,ast.Constant)and type(n.value)is not str]
 need(integers(before)==integers(after),'every non-string constant unchanged')
 compile(result,'<inert V8 source candidate>','exec',dont_inherit=True,optimize=0)
 report={'schema':'persistent_string_promotion_boundary_root_launch_v8_source_conservation_v1','baseline':ref(OLD/name,BASELINES[name]),'future_runtime_path':str(FUTURE/name),'string_literal_count':len(edits),'integer_literal_changes':0,'unchanged_functions':list(olddefs),'all_function_bytes_and_AST_unchanged':True,'all_other_AST_unchanged':True,'all_non_string_constants_unchanged':True,'changes':[d for _,_,_,d in sorted(edits)],'root_issuance_or_confirmation_executed':False,**FALSE}
 return result,report
def read_source(p,expected):
 p=Path(p);s=p.lstat();need(p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and s.st_size<=16*2**20,'bounded canonical source metadata')
 raw=p.read_bytes();z=p.lstat();need((s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and sha(raw)==expected,'stable exact source metadata')
 return raw
def main():
 p=argparse.ArgumentParser();p.add_argument('--parameters-path',required=True);p.add_argument('--parameters-sha256',required=True);args=p.parse_args()
 pr=descriptor(ref(args.parameters_path,args.parameters_sha256));need(Path(pr['path']).parent==H,'owned concrete parameters')
 parameters=json.loads(read_source(pr['path'],pr['sha256']));validate_parameters(parameters)
 files={}
 for name,h in BASELINES.items():
  raw,report=transform(name,read_source(OLD/name,h),parameters);files[name.replace('.py','.candidate.py')]=raw;files[name.replace('.py','.conservation.json')]=encode(report)
 generation={'schema':'persistent_string_promotion_boundary_root_launch_v8_source_generation_v1','parameters':pr,'generator':ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),'files':{str(H/n):sha(b)for n,b in files.items()},'external_control_descriptors_bound_without_dereferencing':parameters['descriptors'],'retained_root_refusal':REFUSAL,'source_clearance_and_runtime_validators_unchanged':True,'root_issuance_or_confirmation_executed':False,'actual_capsule_or_request_created':False,'current_process_absence_observed':False,**FALSE}
 files['source-generation.json']=encode(generation)
 for name in files:need(not(H/name).exists()and not(H/name).is_symlink(),'exclusive candidate output')
 for name,raw in files.items():
  with(H/name).open('xb')as f:f.write(raw)
 print(json.dumps(generation,sort_keys=True))
if __name__=='__main__':main()
