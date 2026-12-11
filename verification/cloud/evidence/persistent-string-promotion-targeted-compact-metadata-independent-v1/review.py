"""Independent exact source conservation and in-memory I/O-contract review."""
import ast,copy,datetime,hashlib,json,pathlib,stat,types
R=pathlib.Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';H=E/'persistent-string-promotion-targeted-compact-metadata-source-v1';OWN=pathlib.Path(__file__).parent
checked={};checks=[]
def need(value,label):
 if not value:raise AssertionError(label)
 checks.append(label)
def raw(path,expected=None):
 p=pathlib.Path(path);s=p.lstat();need(p.is_absolute()and p.is_relative_to(E)and p.resolve(strict=True)==p and p.suffix in('.json','.py','.md')and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded source/metadata '+str(p))
 data=p.read_bytes();t=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns),'stable source identity');sha=hashlib.sha256(data).hexdigest();need(expected is None or expected==sha,'exact source SHA '+str(p));checked[str(p)]=sha;return data
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def flag(d):need(d['proof_acceptance']is False and d['full_port_complete']is False,'false acceptance flags')
manifest=doc(H/'manifest.json','358f3d18caaa015bc93b68fa7a579a7574eac5f35ca73ffd28ba2476f46eeb7e')
freeze=doc(H/'freeze.json','d36dc90f9ec7152c8aeaba7c8783d46dc4a207a674027917df96298898a8edef')
need(freeze['manifest']==ref(H/'manifest.json')and freeze['owned_source_immutable']is True,'exact author freeze closure')
need(len(manifest['files'])==manifest['file_count']==15,'exact frozen fifteen-file source closure')
for p,h in manifest['files'].items():raw(p,h)
raw(H/'freeze-tool-return.json')
fragment=raw(H/'compact_metadata.py','fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962').decode()
builder=raw(H/'build.py','31b8e8ab6e5ac4ecf6a88bb9f3c25fdbd43395d33cb566b7151ca97b8a0e387d').decode()
derivation=doc(H/'derivation.json');flag(manifest);flag(freeze);flag(derivation)
BASELINES={
 'capture':(E/'persistent-string-promotion-boundary-preparation-source-v8/prepare.py','ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15','ATTEMPT',('input-inventory.json','declared-input-refs.json','checked-input-refs.json'),'542479001a0d02ff8df1dc394d79a28a086afa422452955cc3629f5427eff54a'),
 'boundary':(E/'persistent-string-promotion-final-boundary-review-source-v6/review.py','23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68','OUT',('physical-capture.json',),'304f8d35e268284bcc4fea4782f9f92e26975799f2ebfaa814da2b64af585196'),
 'writer':(E/'persistent-string-promotion-gate-materialization-source-v5/materialize.py','de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77','ATTEMPT',('input-inventory.json','declared-input-refs.json','checked-input-refs.json'),'5abbbca72267f8aedfb00756ce85c86af0dddfd6c6dc8e23260d15cbb4dbef0f')}
new_functions={'compact_metadata_bytes','save_compact_metadata'};new_globals={'COMPACT_METADATA_ROOT','COMPACT_METADATA_ARGUMENTS'}
fdefs={n.name:n for n in ast.parse(fragment).body if isinstance(n,ast.FunctionDef)}
need(set(fdefs)==new_functions,'closed two-function shared fragment')
def named(tree):return {n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def assignment(tree,name):return next(n for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets))
def key_of_call(call,role,root,names):
 need(len(call.args)==2 and not call.keywords,'unchanged two positional save arguments')
 arg=call.args[0]
 if role=='boundary':need(isinstance(arg,ast.Constant)and arg.value in names,'boundary exact literal target');return arg.value
 need(isinstance(arg,ast.BinOp)and isinstance(arg.op,ast.Div)and isinstance(arg.left,ast.Name)and arg.left.id==root and isinstance(arg.right,ast.Constant)and arg.right.value in names,'exact inherited absolute target expression');return arg.right.value
conservation={};fixture_count=0
# Fake path and stream implement only in-memory calls. They never touch a path.
events=[];written={}
class FakeStream:
 def __init__(self,path):self.path=path
 def __enter__(self):return self
 def __exit__(self,*args):events.append(('close',self.path))
 def write(self,data):need(type(data)is bytes,'one immutable bytes write');events.append(('write',len(data)));written[self.path]=data;return len(data)
 def flush(self):events.append(('flush',))
 def fileno(self):events.append(('fileno',));return 173
class FakePath(pathlib.PurePosixPath):
 def open(self,mode):
  events.append(('open',str(self),mode));need(mode=='xb','exclusive binary mode')
  if str(self)in written:raise FileExistsError(str(self))
  written[str(self)]=None;return FakeStream(str(self))
def fake_fsync(fd):need(fd==173,'same open stream descriptor fsynced');events.append(('fsync',fd))
fixtures=[{}, {'z':[None,True,False,0,-1,2**63-1,1.25,-0.0],'a':{'line':'first\nsecond\t\\\"','unicode':'caf\u00e9 \u2603 \U0001f600'}}, {'nested':[[{'b':2,'a':1}],[]],'path':'/fictional/repeated/metadata.json','sha':'a'*64}, {'b':2,'a':1}]
for role,(basepath,basesha,root,names,candsha)in BASELINES.items():
 base=raw(basepath,basesha).decode();candidate_path=H/'candidates'/(role+'.candidate.py');candidate=raw(candidate_path,candsha).decode();bt=ast.parse(base);ct=ast.parse(candidate);bd=named(bt);cd=named(ct)
 need(set(cd)==set(bd)|new_functions,role+' exactly two added definitions')
 for name,node in bd.items():
  if name!='main':need(ast.get_source_segment(base,node)==ast.get_source_segment(candidate,cd[name]),role+' byte-conserved definition '+name)
 for name,node in fdefs.items():need(ast.get_source_segment(fragment,node)==ast.get_source_segment(candidate,cd[name]),role+' identical fragment '+name)
 main=cd['main'];calls=[n for n in ast.walk(main)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='save_compact_metadata']
 need(len(calls)==len(names)and sorted(key_of_call(n,role,root,names)for n in calls)==sorted(names),role+' exact closed targeted callset')
 all_calls=[n for n in ast.walk(ct)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='save_compact_metadata'];need(len(all_calls)==len(calls),role+' no compact calls outside main')
 restored=ast.get_source_segment(candidate,main).replace('save_compact_metadata(', 'save(')
 need(restored==ast.get_source_segment(base,bd['main']),role+' main source bytes differ only in targeted call names')
 configured_root=assignment(ct,'COMPACT_METADATA_ROOT');need(isinstance(configured_root.value,ast.Name)and configured_root.value.id==root,role+' root is unchanged inherited Path object')
 rootexpr=assignment(bt,root).value;need(isinstance(rootexpr,ast.Call)and isinstance(rootexpr.func,ast.Name)and rootexpr.func.id=='Path'and len(rootexpr.args)==1,role+' inherited fixed root constructor');rootpath=ast.literal_eval(rootexpr.args[0])
 expected_args=tuple(names)if role=='boundary'else tuple(str(pathlib.PurePosixPath(rootpath)/name)for name in names)
 args_expr=assignment(ct,'COMPACT_METADATA_ARGUMENTS').value;need(isinstance(args_expr,ast.Call)and isinstance(args_expr.func,ast.Name)and args_expr.func.id=='frozenset'and len(args_expr.args)==1 and ast.literal_eval(args_expr.args[0])==expected_args,role+' exact frozen argument allowlist')
 normalized=copy.deepcopy(ct);normalized.body=[n for n in normalized.body if not(isinstance(n,ast.FunctionDef)and n.name in new_functions)and not(isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id in new_globals for t in n.targets))]
 for n in ast.walk(normalized):
  if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='save_compact_metadata':n.func.id='save'
 need(ast.dump(normalized,include_attributes=False)==ast.dump(bt,include_attributes=False),role+' all remaining module AST including globals/caps/paths/predicates conserved')
 # Execute only the exact two pure/write-wrapper functions with fake I/O.
 ns={'json':json,'hashlib':hashlib,'Path':FakePath,'os':types.SimpleNamespace(fsync=fake_fsync),'need':need,'ref':lambda p,d:{'path':str(p),'sha256':d},'COMPACT_METADATA_ROOT':FakePath(rootpath),'COMPACT_METADATA_ARGUMENTS':frozenset(expected_args)}
 selected=ast.Module(body=[cd[n]for n in('compact_metadata_bytes','save_compact_metadata')],type_ignores=[]);exec(compile(selected,'<exact frozen compact functions, fake IO>','exec'),ns)
 pretty_ns={'json':json};exec(compile(ast.Module(body=[bd['encode']],type_ignores=[]),'<unchanged baseline pretty encoder>','exec'),pretty_ns)
 for argument in expected_args:
  for value in fixtures:
   events.clear();written.clear();arg=argument if role=='boundary'else FakePath(argument)
   emitted=ns['compact_metadata_bytes'](value);expected=(json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
   need(emitted==expected and emitted.endswith(b'\n')and not emitted.endswith(b'\n\n'),role+' deterministic exact compact/newline bytes')
   need(json.loads(emitted)==json.loads(pretty_ns['encode'](value)),role+' full semantic equality to unchanged pretty serializer')
   result=ns['save_compact_metadata'](arg,value);destination=str(FakePath(rootpath)/arg)
   need(written=={destination:emitted}and result=={'path':destination,'sha256':hashlib.sha256(emitted).hexdigest()},role+' exact emitted-byte descriptor and sole destination')
   need(events==[('open',destination,'xb'),('write',len(emitted)),('flush',),('fileno',),('fsync',173),('close',destination)],role+' unchanged exclusive write/flush/fsync/close ordering')
   fixture_count+=1
  events.clear()
  try:ns['save_compact_metadata'](arg,fixtures[-1])
  except FileExistsError:need(events==[('open',destination,'xb')],role+' duplicate open cannot overwrite')
  else:raise AssertionError('duplicate output accepted')
  fixture_count+=1
 for invalid in ('history.json','preparation-result.json','root-one-shot-gate.json','outcome.json','first-pass.jsonl','second-pass.jsonl','metadata-capture.json','review-result.json','capture-failure.json','/fictional/physical-capture.json','./physical-capture.json','../physical-capture.json',17,None,object()):
  events.clear();written.clear()
  try:ns['save_compact_metadata'](invalid,{'data':1})
  except (AssertionError,ValueError,TypeError):need(events==[]and written=={},role+' nonallowlisted argument refuses before IO')
  else:raise AssertionError('nonallowlisted argument accepted')
  fixture_count+=1
 for invalid_value in ({'n':float('nan')},{'n':float('inf')},{'n':float('-inf')},{'data':b'bytes'}):
  events.clear();written.clear()
  try:ns['save_compact_metadata'](expected_args[0],invalid_value)
  except (ValueError,TypeError):need(events==[]and written=={},role+' invalid JSON refuses before IO')
  else:raise AssertionError('invalid JSON accepted')
  fixture_count+=1
 need(ns['compact_metadata_bytes']({'b':2,'a':1})==ns['compact_metadata_bytes']({'a':1,'b':2}),role+' ordering-independent deterministic bytes')
 conservation[role]={'baseline':ref(basepath),'candidate':ref(candidate_path),'byte_identical_nonmain_definitions':len(bd)-1,'changed_main_calls':len(calls),'argument_allowlist':list(expected_args),'all_other_AST_unchanged':True,'actual_entrypoint_executed':False}

# Check the frozen pure builder against the independently verified snapshots;
# do not execute its filesystem-writing main or author test harness.
bast=ast.parse(builder);bnames={'need','digest','declarations','target','transform'}
bnodes=[n for n in bast.body if isinstance(n,ast.FunctionDef)and n.name in bnames]
need({n.name for n in bnodes}==bnames,'closed pure builder function selection')
bns={'ast':ast,'hashlib':hashlib,'json':json,'pathlib':pathlib,'E':E,'BASELINES':{r:tuple(v[:4])for r,v in BASELINES.items()},'NEW_NAMES':new_functions|new_globals}
exec(compile(ast.Module(body=bnodes,type_ignores=[]),'<frozen pure source builder only>','exec'),bns)
for role,(p,h,_,_,_)in BASELINES.items():
 rebuilt,record=bns['transform'](role,raw(p,h),fragment.encode());need(rebuilt==raw(H/'candidates'/(role+'.candidate.py')),role+' pure builder reproduces exact concrete candidate')
 need(record['changed_main_function_tokens']==conservation[role]['changed_main_calls']and record['remaining_whole_module_AST_unchanged']is True,role+' builder conservation claim independently confirmed')
 try:bns['transform'](role,raw(p,h)+b'\n',fragment.encode())
 except ValueError:need(True,role+' changed baseline rejected')
 else:raise AssertionError('changed baseline accepted')
need(sum(v['changed_main_calls']for v in conservation.values())==7,'exact total seven targeted changes')
need(sum(v['byte_identical_nonmain_definitions']for v in conservation.values())==76,'all76 inherited nonmain definitions byte-conserved')
raw(__file__)
report={'schema':'persistent_string_promotion_targeted_compact_metadata_independent_source_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'compact_metadata_peer','source_review_passed':True,'blocking_findings':[],'author_manifest':ref(H/'manifest.json'),'author_freeze':ref(H/'freeze.json'),'fragment':ref(H/'compact_metadata.py'),'builder':ref(H/'build.py'),'candidate_conservation':conservation,'pure_fixture_count':fixture_count,'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'scope':'Exact frozen source-only compact candidates and pure builder verified independently. In-memory fake-path/stream fixtures only; no production module top-level or main, real artifact I/O, native/archive payload, process scan or operational runtime. Global pretty encoders, journals/outcomes/history/preparation/gates, source/root controls and every cap/predicate remain unchanged. Candidates retain historical path literals and are not deployable operational sources. Final integrated source/path/hash closure requires root review.','compact_encoding_is_streaming':False,'hard_heap_or_RSS_bound_claimed':False,'final_physical_feasibility_accepted':False,'operational_paths_written':False,'actual_entrypoints_executed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(OWN/'review.json').open('x')as stream:json.dump(report,stream,sort_keys=True,indent=2);stream.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'checks':len(checks),'pure_fixtures':fixture_count,'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
