"""Minimal driverV6 source retry: four path assignments, no runtime function changes."""
import ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;OLD=E/'persistent-string-promotion-final-boundary-review-source-v5'
PINS={'review.py':'49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920','command-template.json':'550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8','capsule-template.json':'5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d','terminal-collection-contract.json':'74028184f34a9db6e53e852cd8b263dc2c52707f175ecade1052c75ba03e23d3'}
FAILURE={'path':str(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'),'sha256':'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'}
FALSE={'execution_authorization':False,'compiler_launch_authorized':False,'actual_driver_executed':False,'actual_scan_executed':False,'gate_issued':False,'proof_acceptance':False,'full_port_complete':False}
def need(v,m):
 if not v:raise ValueError(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def ref(p,h):return {'path':str(p),'sha256':h}
def encode(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def read(p,h):
 p=Path(p);s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20 and p.resolve()==p,'bounded canonical source metadata')
 b=p.read_bytes();t=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns)and sha(b)==h,'stable exact source metadata');return b
def assignment(n):return n.targets[0].id if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)else None
def defs(b):
 t=ast.parse(b);text=b.decode();return {n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n))for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def transform(b):
 need(sha(b)==PINS['review.py'],'exact driverV5 baseline');tree=ast.parse(b);offsets=[0]
 for line in b.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 paths={'HERE':H,'CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json','ROOT_REVIEW':C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json','OUT':E/'persistent-string-promotion-final-boundary-review-v8'}
 edits=[]
 for n in tree.body:
  name=assignment(n)
  if name in paths:edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(name+'=Path('+repr(str(paths[name]))+')').encode(),name))
 need(len(edits)==4 and {name for *_,name in edits}==set(paths),'exact four assignment domain')
 new=b
 for a,z,replacement,_ in sorted(edits,reverse=True):new=new[:a]+replacement+new[z:]
 need(len(defs(b))==22 and defs(b)==defs(new),'all22runtime definitions byte/AST identical')
 need([ast.dump(n,include_attributes=False)for n in tree.body if assignment(n)not in paths]==[ast.dump(n,include_attributes=False)for n in ast.parse(new).body if assignment(n)not in paths],'all remaining module AST identical')
 compile(new,'<inert driverV6>','exec',dont_inherit=True,optimize=0)
 return new,paths
def tables(b):
 ns={'Path':Path,'str':str,'ROOT':R,'C':C,'E':E};out={}
 for key in ('SOURCES','BOOTSTRAP_SOURCES'):
  nodes=[n for n in ast.parse(b).body if assignment(n)==key];need(len(nodes)==1,'one exact source table')
  out[key]=eval(compile(ast.Expression(nodes[0].value),'<authenticated source constants>','eval'),ns)
 return out
def main():
 source,paths=transform(read(OLD/'review.py',PINS['review.py']));sr=ref(H/'review.py',sha(source));failure=json.loads(read(FAILURE['path'],FAILURE['sha256']))
 need(failure['proof_acceptance']is failure['full_port_complete']is False,'refusal does not admit proof')
 command=json.loads(read(OLD/'command-template.json',PINS['command-template.json']));need(len(command['argv'])==9 and command['argv'][5:8]==[str(OLD/'review.py'),PINS['review.py'],PINS['review.py']]and command['argv'][8]is None,'exact inert old command')
 command['argv'][5:8]=[sr['path'],sr['sha256'],sr['sha256']];command['capsule_path']=str(paths['CAPSULE'])
 capsule=json.loads(read(OLD/'capsule-template.json',PINS['capsule-template.json']));need(len(capsule)==20 and capsule['source']==ref(OLD/'review.py',PINS['review.py']),'exact old capsule frame')
 capsule['source']=sr;capsule['root_source_review']=ref(paths['ROOT_REVIEW'],None)
 terminal=json.loads(read(OLD/'terminal-collection-contract.json',PINS['terminal-collection-contract.json']));terminal['collection_path']=str(E/'persistent-string-promotion-final-boundary-review-root-launch-v8/tool-terminal-collection.json');terminal['outcome_path']=str(paths['OUT']/'outcome.json')
 tb=tables(source);required={str(H/'review.py'):sr['sha256'],**{str(p):h for p,h in tb['SOURCES'].values()},**tb['BOOTSTRAP_SOURCES']};need(len(required)==15,'actual SELF+11SOURCES+3BOOTSTRAP exact union')
 conservation={'schema':'persistent_string_promotion_boundary_driver_v6_source_conservation_v1','baseline':ref(OLD/'review.py',PINS['review.py']),'source':sr,'changed_assignments':sorted(paths),'all22runtime_definitions_byte_and_AST_identical':True,'unchanged_definitions':sorted(defs(source)),'all_remaining_module_AST_identical':True,'source_clearance_byte_identical':True,'count_byte_resource_limits_unchanged':True,'root_refusal':FAILURE,'actual_runtime_main_or_payload_capture_called':False,**FALSE}
 requirements={'schema':'persistent_string_promotion_boundary_driver_v6_required_implementation_pins_v1','source':sr,'required_by_unchanged_source_clearance':required,'bootstrap_sources':tb['BOOTSTRAP_SOURCES'],'root_must_physically_authenticate_all15_before_issuance':True,'root_must_run_actual_source_clearance_on_exact_proposed_record':True,'source_clearance_not_weakened':True,**FALSE}
 payloads={'review.py':source,'command-template.json':encode(command),'capsule-template.json':encode(capsule),'terminal-collection-contract.json':encode(terminal),'conservation.json':encode(conservation),'required-implementation-pins.json':encode(requirements)}
 generation={'schema':'persistent_string_promotion_boundary_driver_v6_runtime_source_generation_v1','source':sr,'generator':ref(Path(__file__).resolve(),sha(Path(__file__).read_bytes())),'files':{str(H/n):sha(b)for n,b in payloads.items()},'root_refusal':FAILURE,'writer_v5_root_and_context_pending':True,'final_source_freeze_issued':False,**FALSE}
 payloads['source-generation.json']=encode(generation)
 for n in payloads:need(not(H/n).exists()and not(H/n).is_symlink(),'exclusive source output')
 for n,b in payloads.items():
  with(H/n).open('xb')as f:f.write(b)
 print(json.dumps(generation,sort_keys=True))
if __name__=='__main__':main()
