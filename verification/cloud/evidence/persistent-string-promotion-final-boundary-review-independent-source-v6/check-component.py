"""Independent bounded source component checks. Never executes operational modules."""
import ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent
OLD=E/'persistent-string-promotion-final-boundary-review-source-v5';NEW=E/'persistent-string-promotion-final-boundary-review-source-v6'
PINS={
 str(OLD/'review.py'):'49685c24f2bb98ba327d30c56f5b355b02f3ee8c14dd1a3527e465f872e27920',
 str(OLD/'command-template.json'):'550fe929f6e9a5a6fe21b22eb0903a84408afe5be48d2986eea8744a81b509d8',
 str(OLD/'capsule-template.json'):'5f40e425283b21aba3b769d7b59c16584e56ebaa03ab05cdc5ef9cddccb7199d',
 str(OLD/'terminal-collection-contract.json'):'74028184f34a9db6e53e852cd8b263dc2c52707f175ecade1052c75ba03e23d3',
 str(OLD/'concrete-source-context.json'):'39e6e9921a513394babced5f5dfbce7b6248e6bdbc2c9ac2e56c6f2a26806c00',
 str(NEW/'review.py'):'23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68',
 str(NEW/'build-source.py'):'1185f83fb6558d1ba25d58498c3111f39000f332c119b9f7bed68ed61d37e9f0',
 str(NEW/'conservation.json'):'a4289cd57a5caa3f8824bfe64ca1b3eb47b7a0f26cd938d9fb9ce1dbab025dad',
 str(NEW/'required-implementation-pins.json'):'4659a6c48274dc156b88167daf6af4d1e40b86a048c245205f338fff92667410',
 str(NEW/'command-template.json'):'f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b',
 str(NEW/'capsule-template.json'):'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e',
 str(NEW/'terminal-collection-contract.json'):'da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f',
 str(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json'):'bf893f0cba4bb9c543a09aad1a6bd65b81c3b385f11bbb86108f6da974a2aeb6',
 str(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json'):'ef9d2e65f79bac7ac216d0d6b2aba9c75e58a03ca9c265fa90455d71dac1ac6e',
 str(C/'persistent-string-promotion-final-boundary-v7-root-refusal-disposition-v1.json'):'f7d1b81f79f473fa73b14262b873c6b5c0a1954af84c570ef2889681c1ca06b0'}
CHECKED={};CACHE={};CHECKS=[]
def check(ok,label):
 if not ok:raise ValueError(label)
 CHECKS.append(label)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def strict(raw):
 def pairs(items):
  d={}
  for k,v in items:
   if k in d:raise ValueError('duplicate JSON key')
   d[k]=v
  return d
 def bad(v):raise ValueError('nonfinite JSON')
 return json.loads(raw,object_pairs_hook=pairs,parse_constant=bad)
def read(path,pin):
 path=Path(path);s=path.lstat();check(path.is_absolute()and path.resolve()==path and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded canonical source/metadata '+str(path))
 raw=path.read_bytes();t=path.lstat();check((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns)and digest(raw)==pin,'stable exact source/metadata '+str(path));CHECKED[str(path)]=pin;CACHE[str(path)]=raw;return raw
def doc(path):return strict(CACHE[str(path)])
def assignments(tree):
 return {n.targets[0].id:n for n in tree.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)}
def definitions(raw):
 text=raw.decode();return {n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(text,n))for n in ast.parse(raw).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def constants(raw):
 aa=assignments(ast.parse(raw));ns={'Path':Path,'str':str,'ROOT':R,'C':C,'E':E}
 out={}
 for k in ('SOURCES','BOOTSTRAP_SOURCES'):
  check(all(not isinstance(n,(ast.Attribute,ast.Subscript,ast.Lambda,ast.ListComp,ast.DictComp,ast.GeneratorExp))for n in ast.walk(aa[k].value)),'literal-only source table '+k)
  check(all(isinstance(n.func,ast.Name)and n.func.id in ('Path','str')for n in ast.walk(aa[k].value)if isinstance(n,ast.Call)),'allowed table constructors '+k)
  out[k]=eval(compile(ast.Expression(aa[k].value),'<fixed source tables>','eval'),ns)
 return out
def pure_clearance(raw,selfpath,tables,builder):
 names={'need','source_clearance'};nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef)and n.name in names];check({n.name for n in nodes}==names,'exact isolated driver pure definitions')
 scope={'SELF':selfpath,**tables};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<isolated actual source_clearance>','exec'),scope);return lambda review,pins:scope['source_clearance'](review,digest(raw),pins,{'builder':builder})
def expect_error(fn,message,label):
 try:fn()
 except ValueError as e:check(str(e)==message,label)
 else:raise ValueError('expected refusal: '+label)
def merge(*maps):
 out={}
 for m in maps:
  for p,d in m.items():check(p not in out or out[p]==d,'no pin conflict '+p);out[p]=d
 return out
def main():
 for p,d in PINS.items():read(p,d)
 old=CACHE[str(OLD/'review.py')];new=CACHE[str(NEW/'review.py')];ot=ast.parse(old);nt=ast.parse(new);oa=assignments(ot);na=assignments(nt)
 changed={k for k in oa if ast.dump(oa[k],include_attributes=False)!=ast.dump(na[k],include_attributes=False)}
 check(changed=={'HERE','CAPSULE','ROOT_REVIEW','OUT'},'exact four changed assignments')
 expected_paths={'HERE':NEW,'CAPSULE':C/'persistent-string-promotion-final-boundary-review-root-capsule-v8.json','ROOT_REVIEW':C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json','OUT':E/'persistent-string-promotion-final-boundary-review-v8'}
 for k,p in expected_paths.items():check(isinstance(na[k].value,ast.Call)and ast.literal_eval(na[k].value.args[0])==str(p),'exact fresh route '+k)
 check(definitions(old)==definitions(new)and len(definitions(new))==22,'all 22 runtime definitions byte and AST identical')
 check([ast.dump(n,include_attributes=False)for n in ot.body if n not in [oa[k]for k in changed]]==[ast.dump(n,include_attributes=False)for n in nt.body if n not in [na[k]for k in changed]],'all other module AST identical')
 expected=old
 offsets=[0]
 for line in old.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 edits=[]
 for k in changed:
  n=oa[k];edits.append((offsets[n.lineno-1]+n.col_offset,offsets[n.end_lineno-1]+n.end_col_offset,(k+'=Path('+repr(str(expected_paths[k]))+')').encode()))
 for a,b,v in sorted(edits,reverse=True):expected=expected[:a]+v+expected[b:]
 check(expected==new,'independent exact byte reconstruction of all source')
 compile(new,'<syntax only, never executed>','exec',dont_inherit=True,optimize=0)
 tables=constants(new);check(tables==constants(old),'all actual dependency and bootstrap constants unchanged')
 required={str(NEW/'review.py'):digest(new),**{str(p):d for p,d in tables['SOURCES'].values()},**tables['BOOTSTRAP_SOURCES']}
 check(len(required)==15 and len(tables['SOURCES'])==11 and len(tables['BOOTSTRAP_SOURCES'])==3,'15 exact implementation pins')
 for p,d in required.items():read(p,d)
 req=doc(NEW/'required-implementation-pins.json');check(req['required_by_unchanged_source_clearance']==required and req['bootstrap_sources']==tables['BOOTSTRAP_SOURCES'],'requirements exactly derived from actual source')
 conservation=doc(NEW/'conservation.json');check(set(conservation['changed_assignments'])==changed and conservation['unchanged_definitions']==sorted(definitions(new)),'conservation metadata exact')
 command=doc(OLD/'command-template.json');command['argv'][5:8]=[str(NEW/'review.py'),digest(new),digest(new)];command['capsule_path']=str(expected_paths['CAPSULE']);check(command==doc(NEW/'command-template.json'),'exact command template substitutions')
 check(len(command['argv'])==9 and command['argv'][-1]is None,'nine argv and sole runtime digest stays null')
 capsule=doc(OLD/'capsule-template.json');capsule['source']={'path':str(NEW/'review.py'),'sha256':digest(new)};capsule['root_source_review']={'path':str(expected_paths['ROOT_REVIEW']),'sha256':None};check(capsule==doc(NEW/'capsule-template.json'),'exact capsule template substitutions')
 terminal=doc(OLD/'terminal-collection-contract.json');terminal['collection_path']=str(E/'persistent-string-promotion-final-boundary-review-root-launch-v8/tool-terminal-collection.json');terminal['outcome_path']=str(expected_paths['OUT']/'outcome.json');check(terminal==doc(NEW/'terminal-collection-contract.json'),'exact terminal template substitutions')
 for value in (req,conservation,command,terminal):
  for k in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):check(value[k]is False,'source-only false flag '+k)
 builder_raw=CACHE[str(tables['SOURCES']['builder'][0])];bt=ast.parse(builder_raw);ba=assignments(bt);nodes=[ba['FALSE']]+[n for n in bt.body if isinstance(n,ast.FunctionDef)and n.name in ('require','false')];check(len(nodes)==3,'exact MAT7 pure false-check extraction');builder={};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<isolated actual MAT7 false check>','exec'),builder)
 current=pure_clearance(new,NEW/'review.py',tables,builder);prior=pure_clearance(old,OLD/'review.py',tables,builder)
 oldroot=doc(C/'persistent-string-promotion-final-boundary-review-root-source-review-v5.json');oldcaps=doc(C/'persistent-string-promotion-final-boundary-review-root-capsule-v7.json');check(len(oldroot['checked_files'])==195,'exact old issued 195-pin root map')
 expect_error(lambda:prior(oldroot,oldcaps['input_refs']),'source clearance omits exact implementation','actual old issued root reproduces bootstrap refusal')
 expect_error(lambda:current(oldroot,oldcaps['input_refs']),'source clearance omits exact implementation','actual new checker rejects unchanged old issued root')
 missing={p:d for p,d in {str(OLD/'review.py'):digest(old),**{str(p):d for p,d in tables['SOURCES'].values()},**tables['BOOTSTRAP_SOURCES']}.items()if oldroot['checked_files'].get(p)!=d};check(missing==tables['BOOTSTRAP_SOURCES'],'old refusal has exactly three missing bootstrap pins')
 context=doc(OLD/'concrete-source-context.json')['required_root_driver_clearance_context_pins'];check(len(context)==132,'preserved complete old 132-entry context')
 union=merge(required,context);fixture=copy.deepcopy(oldroot);fixture['checked_files']=union;current(fixture,dict(union));check(True,'unissued exact15 plus full132 proposed fixture passes actual unchanged source_clearance')
 for p in required:
  changed=copy.deepcopy(fixture);del changed['checked_files'][p];expect_error(lambda:current(changed,dict(union)),'source clearance omits exact implementation','each exact implementation omission rejected '+p)
 extra={p:d for p,d in union.items()if p not in required};check(bool(extra),'nonimplementation context exists')
 for p in extra:
  pinmap=dict(union);del pinmap[p];expect_error(lambda:current(fixture,pinmap),'complete source clearance closure omitted from final map','each complete context omission rejected '+p)
 for k in ('proof_acceptance','full_port_complete','execution_authorization','compiler_launch_authorized'):
  changed=copy.deepcopy(fixture);changed[k]=True
  try:current(changed,dict(union))
  except ValueError:check(True,'positive authority or acceptance rejected '+k)
  else:raise ValueError('positive acceptance allowed '+k)
 result={'schema':'persistent_string_promotion_driver_v6_independent_component_checks_v1','reviewer':'retry_scope_peer','checks':CHECKS,'check_count':len(CHECKS),'checked_files':dict(sorted(CHECKED.items())),'required_implementation_pins':required,'old_issued_root_missing_bootstrap_pins':missing,'old_context_count':132,'proposed_unissued_fixture_union_count':len(union),'proposed_fixture_is_not_issued_root_record':True,'full_final_writer_post_failure_context_review_pending':True,'all22runtime_definitions_byte_identical':True,'exact_changed_assignments':sorted(expected_paths),'blocking_findings':[],'actual_runtime_main_or_payload_capture_called':False,'operational_sources_imported':False,'native_payloads_read':False,'actual_driver_executed':False,'actual_scan_executed':False,'execution_authorization':False,'compiler_launch_authorized':False,'gate_issued':False,'current_process_absence_observed':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
 with(H/'component-checks.json').open('xb')as f:f.write((json.dumps(result,sort_keys=True,indent=2,allow_nan=False)+'\n').encode())
 print(json.dumps({'check_count':len(CHECKS),'checked_count':len(CHECKED),'required_implementation_count':len(required),'fixture_union_count':len(union),'result_sha256':digest((H/'component-checks.json').read_bytes()),'blocking_findings':[]}))
if __name__=='__main__':main()
