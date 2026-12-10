"""Independent bounded V1-to-V2 conservation check; whitelist labels stay labels."""
import ast
import copy
import hashlib
import json
from pathlib import Path

E=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
OLD=E/'persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py'
NEW=E/'persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
WHITELIST=E/'persistent-string-promotion-boundary-builder-source-v2/precommand-failure-controls.json'
PINS={str(OLD):'917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff',
 str(NEW):'c0a124febe5343c087ab963fe3804a7c720226b9bbc939aad1f52aa576892d9b',
 str(WHITELIST):'06da30cb0ac9a2268e3a9f72359f5088e2f9bbf3bd46dca554fc6e12d33edf51'}
buffers={p:Path(p).read_bytes() for p in PINS}
for p,h in PINS.items():assert hashlib.sha256(buffers[p]).hexdigest()==h,p
old,new=ast.parse(buffers[str(OLD)]),ast.parse(buffers[str(NEW)])
def dump(node):return ast.dump(node,include_attributes=False)
def definitions(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignments(tree):
 result={}
 for n in tree.body:
  if isinstance(n,ast.Assign):
   assert len(n.targets)==1 and isinstance(n.targets[0],ast.Name)
   result[n.targets[0].id]=n
 return result
checks=[]
def check(name,value):
 assert value,name
 checks.append(name)
od,nd=definitions(old),definitions(new)
added=sorted(nd.keys()-od.keys());removed=sorted(od.keys()-nd.keys())
changed=sorted(k for k in od.keys()&nd.keys() if dump(od[k])!=dump(nd[k]))
unchanged=sorted(k for k in od.keys()&nd.keys() if dump(od[k])==dump(nd[k]))
check('exact two new pure functions',added==['precommand_failure','precommand_failure_contract'] and not removed)
check('exact three changed existing functions',changed==['portable_collection','portable_decoder_job','prepare'])
check('25 shared definitions unchanged including both memory classes',len(unchanged)==25 and {'Memory','RetainedSnapshot','materialize','archive_bytes','source_closure','retained_pure_functions'}.issubset(unchanged))
oa,na=assignments(old),assignments(new)
check('same eleven top-level assignments',set(oa)==set(na) and len(oa)==11)
check('only SOURCES assignment changes',all(dump(oa[k])==dump(na[k]) for k in oa if k!='SOURCES'))
def source_entries(node):
 assert isinstance(node.value,ast.Dict)
 return {ast.literal_eval(k):v for k,v in zip(node.value.keys,node.value.values)}
osrc,nsrc=source_entries(oa['SOURCES']),source_entries(na['SOURCES'])
changed_refs=sorted(k for k in osrc.keys()&nsrc.keys() if dump(osrc[k])!=dump(nsrc[k]))
check('only three outer source references change',changed_refs==['portable_outer','portable_outer_peer','portable_outer_template'])
check('only precommand whitelist source reference added',nsrc.keys()-osrc.keys()=={'precommand_failure_controls'} and not osrc.keys()-nsrc.keys() and len(osrc)==21 and len(nsrc)==22)
check('imports and top-level docstring unchanged',[dump(n) for n in old.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Expr))]==[dump(n) for n in new.body if isinstance(n,(ast.Import,ast.ImportFrom,ast.Expr))])
normal=copy.deepcopy(new);normdefs=definitions(normal)
normal.body=[n for n in normal.body if not isinstance(n,ast.FunctionDef) or n.name not in added]
normal.body=[copy.deepcopy(oa['SOURCES']) if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='SOURCES' else n for n in normal.body]
class SwapOnePath(ast.NodeTransformer):
 def __init__(self):self.count=0
 def visit_Constant(self,node):
  if node.value=='/hol-remaining100-success-portable-root-launch-v2/tool-terminal-collection.json':
   self.count+=1;return ast.Constant(value='/hol-remaining100-success-portable-root-launch-v1/tool-terminal-collection.json')
  return node
swap=SwapOnePath();swap.visit(normdefs['portable_collection'])
check('portable_collection differs only in one versioned destination suffix',swap.count==1 and dump(normdefs['portable_collection'])==dump(od['portable_collection']))
def remove_statement(fn,text):
 target=dump(ast.parse(text).body[0]);matched=[i for i,n in enumerate(fn.body) if dump(n)==target]
 assert len(matched)==1,(fn.name,text,matched)
 fn.body.pop(matched[0])
remove_statement(normdefs['prepare'],"precommand_failure(memory,binding['post_disposition_jobs'],binding['recorded_utc'])")
check('prepare inserts only mandatory precommand validation',dump(normdefs['prepare'])==dump(od['prepare']))
remove_statement(normdefs['portable_decoder_job'],"failure=precommand_failure(memory,binding['post_disposition_jobs'],activation['issued_utc'])")
remove_statement(normdefs['portable_decoder_job'],"require(utc(memory.doc(producer_job['outcome'])['finished_utc'])<=utc(failure['recorded_utc']),'selected archive predates its retained precommand refusal disposition')")
check('decoder inserts only precommand validation and archive chronology',dump(normdefs['portable_decoder_job'])==dump(od['portable_decoder_job']))
check('entire normalized module AST equals V1',dump(normal)==dump(old))
whitelist=json.loads(buffers[str(WHITELIST)])
check('whitelist source closed five fields',set(whitelist)=={'schema','root_disposition','checked_files','proof_acceptance','full_port_complete'})
check('whitelist has exact eleven label pins and false acceptance',len(whitelist['checked_files'])==11 and whitelist['schema']=='persistent_string_promotion_boundary_precommand_control_whitelist_v1' and whitelist['proof_acceptance'] is False and whitelist['full_port_complete'] is False)
check('whitelist root label has exact path and hash descriptor',set(whitelist['root_disposition'])=={'path','sha256'} and whitelist['root_disposition']=={'path':'/workspace/conleche-to-hol-rocq/verification/cloud/hol-remaining100-success-portable-precommand-failure-root-disposition-v1.json','sha256':'0d51437458dcaac9fc725394d619c015a733748625338677c6e8bb7ab2ee7e67'})
calls={ast.unparse(n.func) for k in added for n in ast.walk(nd[k]) if isinstance(n,ast.Call)}
check('new functions use only pure checks and supplied-memory methods',calls=={'exact','require','type','len','all','utc','false','ref','memory.doc','memory.map','precommand_failure_contract'})
print(json.dumps(dict(schema='persistent_string_promotion_boundary_builder_v2_independent_ast_conservation_v1',
 all_passed=True,check_count=len(checks),checks=checks,source_pins=PINS,
 old_top_level_count=len(old.body),new_top_level_count=len(new.body),
 old_function_count=26,new_function_count=28,old_class_count=2,new_class_count=2,
 unchanged_existing_definition_count=len(unchanged),unchanged_existing_definitions=unchanged,
 changed_existing_definitions=changed,added_definitions=added,removed_definitions=removed,
 changed_source_references=changed_refs,added_source_references=['precommand_failure_controls'],
 whitelist_target_files_dereferenced=False,root_failure_record_read=False,
 source_only=True,actual_boundary_validated=False,execution_authorization=False,
 compiler_launch_authorized=False,proof_acceptance=False,full_port_complete=False),indent=2,sort_keys=True))
