"""Small source/in-memory tests; no operational source import or file writer."""
import ast,hashlib,json,pathlib,types
H=pathlib.Path(__file__).parent;checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
build={'__name__':'_pure_compact_transform','__file__':str(H/'build.py')};exec(compile((H/'build.py').read_bytes(),str(H/'build.py'),'exec'),build)
fragment=(H/'compact_metadata.py').read_bytes();tree=ast.parse(fragment);functions=[n for n in tree.body if isinstance(n,ast.FunctionDef)]
record=json.loads((H/'derivation.json').read_text());fixture={'z':[False,None,0,-23,1.25], 'alpha':{'line':'x\ny','unicode':'café 😀','quote':'"\\'},'empty':{}}
expected=(json.dumps(fixture,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
alltraces={}
for row in record['candidates']:
 role=row['role'];baseline=pathlib.Path(row['baseline']['path']).read_bytes();candidate=pathlib.Path(row['candidate']['path']).read_bytes()
 replay,_=build['transform'](role,baseline,fragment);need(replay==candidate,'exact held candidate reconstruction '+role)
 try:build['transform'](role,baseline+b'\n',fragment)
 except ValueError:checks.append('wrong baseline hash refused '+role)
 else:raise AssertionError('wrong baseline admitted')
 # Fake paths do not hold or call a real filesystem object.
 storage={};trace=[];fsync_failure=[False]
 class FakePath:
  def __init__(self,p):self.value=str(pathlib.PurePosixPath(str(p)))
  def __str__(self):return self.value
  def __truediv__(self,p):return FakePath(pathlib.PurePosixPath(self.value)/str(p))
  def open(self,mode):
   trace.append(('open',str(self),mode));need(mode=='xb','exclusive binary mode '+role)
   if self.value in storage:raise FileExistsError(self.value)
   storage[self.value]=b'';return Stream(self.value)
 class Stream:
  def __init__(self,p):self.p=p
  def __enter__(self):trace.append(('enter',));return self
  def write(self,b):need(type(b)is bytes,'immutable emitted bytes '+role);trace.append(('write',b));storage[self.p]+=b
  def flush(self):trace.append(('flush',))
  def fileno(self):trace.append(('fileno',));return 17
  def __exit__(self,*unused):trace.append(('exit',));return False
 def fsync(fd):
  trace.append(('fsync',fd))
  if fsync_failure[0]:raise OSError('fictional fsync failure')
 def ref(p,d):trace.append(('ref',str(p),d));return {'path':str(p),'sha256':d}
 ns={'json':json,'hashlib':hashlib,'Path':FakePath,'os':types.SimpleNamespace(fsync=fsync),'need':need,'ref':ref,'COMPACT_METADATA_ROOT':FakePath(row['output_root']),'COMPACT_METADATA_ARGUMENTS':frozenset(row['allowlisted_arguments'])}
 exec(compile(ast.Module(body=functions,type_ignores=[]),'<exact shared compact fragment>','exec'),ns)
 for arg in row['allowlisted_arguments']:
  trace.clear();value=arg if role=='boundary'else FakePath(arg);result=ns['save_compact_metadata'](value,fixture);path=str(FakePath(row['output_root'])/arg)
  need(storage[path]==expected,'complete deterministic compact bytes '+role+' '+arg)
  need(json.loads(storage[path])==fixture,'all metadata fields survive '+role+' '+arg)
  need(result=={'path':path,'sha256':hashlib.sha256(expected).hexdigest()},'ref hashes actual emitted bytes '+role+' '+arg)
  need([x[0]for x in trace]==['open','enter','write','flush','fileno','fsync','exit','ref'],'unchanged exact write/flush/fsync/ref order '+role+' '+arg)
  need(trace[0]==('open',path,'xb')and trace[5]==('fsync',17),'exact destination and fd '+role+' '+arg)
  prior=list(trace);trace.clear()
  try:ns['save_compact_metadata'](value,fixture)
  except FileExistsError:need(trace==[('open',path,'xb')]and storage[path]==expected,'occupied output refuses without overwrite '+role+' '+arg)
  else:raise AssertionError('occupied output overwritten')
  alltraces[role+':'+arg]=[x[0]for x in prior]
 for arg in('history.json','post-disposition-history.json','preparation-result.json','root-one-shot-gate.json','outcome.json','first-pass.jsonl','second-pass.jsonl','issuance.json','/unowned/input-inventory.json','../physical-capture.json'):
  trace.clear()
  try:ns['save_compact_metadata'](arg,fixture)
  except AssertionError:need(trace==[],'unlisted output refused before I/O '+role+' '+arg)
  else:raise AssertionError('unlisted output accepted')
 for invalid in({'x':float('nan')},{'x':float('inf')},{'x':b'bytes'}):
  trace.clear()
  try:ns['save_compact_metadata'](row['allowlisted_arguments'][0],invalid)
  except(ValueError,TypeError):need(trace==[],'non-JSON/nonfinite refused before I/O '+role)
  else:raise AssertionError('invalid JSON accepted')
 need(ns['compact_metadata_bytes'](fixture)==ns['compact_metadata_bytes'](dict(reversed(list(fixture.items())))),'dictionary order independent '+role)
 oldencode=next(n for n in ast.parse(baseline).body if isinstance(n,ast.FunctionDef)and n.name=='encode');pretty={'json':json};exec(compile(ast.Module(body=[oldencode],type_ignores=[]),'<unchanged pretty encode>','exec'),pretty)
 need(json.loads(pretty['encode'](fixture))==json.loads(expected)and pretty['encode'](fixture)!=expected,'pretty remains distinct but semantically equal '+role)
 storage.clear();trace.clear();fsync_failure[0]=True
 try:ns['save_compact_metadata'](row['allowlisted_arguments'][0],fixture)
 except OSError:need([x[0]for x in trace]==['open','enter','write','flush','fileno','fsync','exit'],'fsync failure propagated without returned descriptor '+role)
 else:raise AssertionError('fsync failure swallowed')
report={'schema':'persistent_string_promotion_targeted_compact_metadata_author_checks_v1','checks_passed':len(checks),'checks':checks,'write_traces':alltraces,'all_fixtures_owned_in_memory':True,'operational_modules_imported':False,'operational_output_paths_accessed':False,'runtime_sources_executed':False,'native_payloads_read':False,'hard_heap_bound_claimed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-checks.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'schema':report['schema'],'full_port_complete':False},sort_keys=True))
