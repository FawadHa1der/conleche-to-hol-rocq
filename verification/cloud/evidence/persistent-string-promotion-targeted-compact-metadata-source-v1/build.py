"""Pure exact source transform plus an exclusive held-candidate writer."""
import ast,hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=pathlib.Path(__file__).parent
BASELINES={
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15','ATTEMPT',('input-inventory.json','declared-input-refs.json','checked-input-refs.json')),
 'boundary':(E/'persistent-string-promotion-final-boundary-review-source-v6/review.py','23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68','OUT',('physical-capture.json',)),
 'writer':(E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77','ATTEMPT',('input-inventory.json','declared-input-refs.json','checked-input-refs.json'))}
NEW_NAMES={'compact_metadata_bytes','save_compact_metadata','COMPACT_METADATA_ROOT','COMPACT_METADATA_ARGUMENTS'}
def need(v,m):
 if not v:raise ValueError(m)
def digest(b):return hashlib.sha256(b).hexdigest()
def declarations(tree):
 names=[]
 for n in tree.body:
  if isinstance(n,(ast.FunctionDef,ast.ClassDef)):names.append(n.name)
  elif isinstance(n,ast.Assign):names.extend(t.id for t in n.targets if isinstance(t,ast.Name))
 return set(names)
def target(call,role,root,names):
 if not isinstance(call,ast.Call)or not isinstance(call.func,ast.Name)or call.func.id!='save' or len(call.args)!=2 or call.keywords:return None
 arg=call.args[0]
 if role=='boundary':return arg.value if isinstance(arg,ast.Constant)and arg.value in names else None
 if isinstance(arg,ast.BinOp)and isinstance(arg.op,ast.Div)and isinstance(arg.left,ast.Name)and arg.left.id==root and isinstance(arg.right,ast.Constant)and arg.right.value in names:return arg.right.value
 return None
def transform(role,baseline,fragment):
 path,sha,root,names=BASELINES[role];need(type(baseline)is bytes and digest(baseline)==sha,'exact frozen baseline '+role)
 need(type(fragment)is bytes,'fragment bytes');source=baseline.decode();f=fragment.decode();tree=ast.parse(source);ft=ast.parse(f)
 need(not(declarations(tree)&NEW_NAMES),'new fragment names absent')
 need({n.name for n in ft.body if isinstance(n,ast.FunctionDef)}=={'compact_metadata_bytes','save_compact_metadata'},'exact two-function fragment')
 main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
 calls=[n for n in ast.walk(main)if target(n,role,root,names)];need(len(calls)==len(names)and {target(n,role,root,names)for n in calls}==set(names),'exact one call for every allowed output')
 rootnode=next(n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==root for t in n.targets))
 need(isinstance(rootnode,ast.Call)and isinstance(rootnode.func,ast.Name)and rootnode.func.id=='Path'and len(rootnode.args)==1,'literal baseline output root')
 rootpath=ast.literal_eval(rootnode.args[0]);need(type(rootpath)is str and rootpath.startswith(str(E)+'/'),'fixed inherited output root')
 args=tuple(names)if role=='boundary'else tuple(str(pathlib.PurePosixPath(rootpath)/n)for n in names)
 lines=source.splitlines(keepends=True);offsets=[0]
 for line in lines:offsets.append(offsets[-1]+len(line))
 replacements=[]
 for call in calls:
  pos=offsets[call.func.lineno-1]+call.func.col_offset;need(source[pos:pos+4]=='save','exact function token');replacements.append(pos)
 altered=source
 for pos in sorted(replacements,reverse=True):altered=altered[:pos]+'save_compact_metadata'+altered[pos+4:]
 insertion=offsets[main.lineno-1]
 config='COMPACT_METADATA_ROOT = '+root+'\nCOMPACT_METADATA_ARGUMENTS = frozenset('+repr(args)+')\n\n'
 embedded='\n\n'.join(ast.get_source_segment(f,n)for n in ft.body if isinstance(n,ast.FunctionDef))
 altered=altered[:insertion]+config+embedded+'\n\n'+altered[insertion:]
 after=ast.parse(altered);original_defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))};newdefs={n.name:n for n in after.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 need(set(newdefs)==set(original_defs)|{'compact_metadata_bytes','save_compact_metadata'},'only two definitions added')
 for name,n in original_defs.items():
  if name!='main':need(ast.get_source_segment(source,n)==ast.get_source_segment(altered,newdefs[name]),'byte-identical inherited definition '+name)
 normalized=ast.parse(altered);normalized.body=[n for n in normalized.body if not(isinstance(n,ast.FunctionDef)and n.name in NEW_NAMES)and not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in NEW_NAMES for t in n.targets))]
 normalized_main=next(n for n in normalized.body if isinstance(n,ast.FunctionDef)and n.name=='main')
 changed=[]
 for n in ast.walk(normalized_main):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='save_compact_metadata':n.func.id='save';changed.append(target(n,role,root,names))
 need(sorted(changed)==sorted(names),'only selected main call names changed')
 need(ast.dump(normalized,include_attributes=False)==ast.dump(tree,include_attributes=False),'remaining whole-module AST unchanged')
 for name in('compact_metadata_bytes','save_compact_metadata'):
  fn=next(n for n in ft.body if isinstance(n,ast.FunctionDef)and n.name==name);need(ast.get_source_segment(f,fn)==ast.get_source_segment(altered,newdefs[name]),'identical shared fragment '+name)
 return altered.encode(),{'role':role,'baseline':{'path':str(path),'sha256':sha},'inherited_definition_count':len(original_defs),'unchanged_nonmain_definition_count':len(original_defs)-1,'changed_main_function_tokens':len(calls),'allowlisted_arguments':list(args),'output_root':rootpath,'global_pretty_encode_unchanged':True,'journal_and_outcome_encodings_unchanged':True,'history_preparation_gate_encodings_unchanged':True,'remaining_whole_module_AST_unchanged':True,'operational_paths_written':False,'held_source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def main():
 fragment=(H/'compact_metadata.py').read_bytes();out=H/'candidates';out.mkdir(exist_ok=False);records=[]
 for role,(path,_,_,_)in BASELINES.items():
  raw,record=transform(role,path.read_bytes(),fragment);p=out/(role+'.candidate.py')
  with p.open('xb')as f:f.write(raw)
  record['candidate']={'path':str(p),'sha256':digest(raw)};records.append(record)
 data={'schema':'persistent_string_promotion_targeted_compact_metadata_derivation_v1','fragment':{'path':str(H/'compact_metadata.py'),'sha256':digest(fragment)},'builder':{'path':str(H/'build.py'),'sha256':digest(pathlib.Path(__file__).read_bytes())},'candidates':records,'only_targeted_seven_save_calls_changed':True,'candidate_execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 with(H/'derivation.json').open('x')as f:json.dump(data,f,sort_keys=True,indent=2);f.write('\n')
 print(json.dumps({'candidates':records,'fragment':data['fragment'],'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
