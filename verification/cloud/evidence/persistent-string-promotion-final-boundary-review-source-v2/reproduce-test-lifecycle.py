"""Mocked main control flow only. No physical capture, resource query or full validator claim."""
import contextlib,datetime,hashlib,io,json,types
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-source-v2')
p=H/'review.py';source=p.read_bytes();source_sha=hashlib.sha256(source).hexdigest();assert source_sha=='af9593df5b1547000274bf5c8b481048f6bb320c33153d78691761b616ee3f1b'
cases=[]
def run(fault=None):
 n={'__name__':'_fictional_lifecycle','__file__':str(p)};exec(compile(source,str(p),'exec'),n)
 trace=[];saved={}
 def event(name):
  trace.append(name)
  if fault==name:raise ValueError('fictional fault '+name)
 class Stream:
  def __init__(self,path):self.path=path
  def __enter__(self):event('open-outcome');return self
  def __exit__(self,*args):return False
  def write(self,raw):event('write-outcome');saved[self.path]=raw
  def flush(self):pass
  def fileno(self):return 999999
 class VPath:
  def __init__(self,path):self.path=str(path)
  def __str__(self):return self.path
  def __truediv__(self,other):return VPath(self.path+'/'+str(other))
  def mkdir(self,exist_ok):assert exist_ok is False;event('mkdir')
  def open(self,mode):assert mode=='xb';return Stream(self.path)
 n['OUT']=VPath(n['OUT']);n['os']=types.SimpleNamespace(fsync=lambda _:None)
 now='2030-01-01T01:00:10+00:00';n['utc']=lambda:now
 pins={str(n['CAPSULE']):'1'*64,str(n['ROOT_REVIEW']):'2'*64}
 cap={'recorded_utc':'2030-01-01T01:00:08+00:00','root_source_review':{'path':str(n['ROOT_REVIEW']),'sha256':'2'*64},'scan_outcome':{'path':'fictional-scan','sha256':'3'*64}}
 rootraw=n['encode']({'recorded_utc':'2030-01-01T01:00:07+00:00'})
 scanraw=n['encode']({'started_utc':'2030-01-01T01:00:05+00:00'});pins['fictional-scan']=n['sha'](scanraw);cap['scan_outcome']['sha256']=pins['fictional-scan'];capraw=n['encode'](cap)
 class Capture:
  def __init__(self,selected):
   self.bootstrap=len(selected)==1;self.pins=selected;self.identities={};self.parents={};self.first_reads=[];self.second_reads=[];self.closures=[];self.failures=[];self.total=0
  def read_all(self):
   event('bootstrap'if self.bootstrap else'first-read')
   return {str(n['CAPSULE']):capraw}if self.bootstrap else{str(n['CAPSULE']):capraw,str(n['ROOT_REVIEW']):rootraw,'fictional-scan':scanraw}
  def reread_all(self):event('second-read');return {'final_identity_closure':{'old':True}}
  def finish(self):event('final-closure');return {'latest':True}
 def checked(path,digest):event('checked');return rootraw if str(path)==str(n['ROOT_REVIEW'])else source
 def resource():event('resource');return {'effective_headroom_bytes':0 if fault=='low-headroom' else 11*2**30}
 modules={'capture':{'Capture':Capture},'post':{'strict_json':json.loads},'builder':{'utc':datetime.datetime.fromisoformat}}
 n['load_sources']=lambda:(modules,{'memory_sample':resource},checked,{})
 n['capsule_pins']=lambda *args:pins;n['source_clearance']=lambda *args:None
 n['verify_preparation']=lambda *args:(event('verify-preparation')or{}, {}, {'recorded_utc':'2030-01-01T01:00:04+00:00'})
 prepared={'leaders':[{'fictional':True}],'required_absent_pids':[99],'post_disposition_sessions':[1]}
 n['replay_preparation']=lambda *args:(event('replay-prepare')or prepared,{'recovery':{}},{},{})
 n['verify_scan']=lambda *args:event('verify-scan')
 n['boundary_record']=lambda *args:(event('build-report')or{'fictional_lifecycle_only':True})
 def save(name,value):
  event('save-'+name);raw=n['encode'](value);saved[str(n['OUT']/name)]=raw;return n['ref'](n['OUT']/name,n['sha'](raw))
 n['save']=save;n['sys']=types.SimpleNamespace(argv=[str(p),source_sha,'1'*64])
 out=io.StringIO()
 with contextlib.redirect_stdout(out):code=n['main']()
 outcome=json.loads(out.getvalue());assert outcome['proof_acceptance']is False and outcome['full_port_complete']is False
 return code,outcome,trace,saved
code,outcome,trace,saved=run();assert code==0 and outcome['two_complete_independent_reads']is True and outcome['actual_preparation_and_scan_terminals_verified']is True
assert trace.index('resource')<trace.index('first-read')<trace.index('replay-prepare')<trace.index('second-read')<trace.index('final-closure')<trace.index('save-independent-final-boundary-review.json')
physical=json.loads(next(v for k,v in saved.items()if k.endswith('/physical-capture.json')));assert physical['final_identity_closure']=={'latest':True}
assert next(v for k,v in saved.items()if k.endswith('/outcome.json'))==(json.dumps(outcome,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()
cases.append({'name':'explicitly mocked successful lifecycle ordering and latest closure','accepted':True})
for fault in ['mkdir','resource','low-headroom','first-read','verify-preparation','replay-prepare','verify-scan','second-read','final-closure','save-physical-capture.json','save-review-result.json','save-independent-final-boundary-review.json','open-outcome','write-outcome']:
 code,outcome,trace,saved=run(fault);assert code==1 and outcome['status']=='failed',fault
 if fault not in ('open-outcome','write-outcome'):assert not any(k.endswith('/independent-final-boundary-review.json')for k in saved),fault
 if fault=='low-headroom':assert 'first-read'not in trace
 if fault in ('first-read','verify-preparation','replay-prepare','verify-scan','second-read','final-closure'):
  failure=json.loads(next(v for k,v in saved.items()if k.endswith('/capture-failure.json')));assert set(failure)==set('input_refs leaf_identities parent_identities first_reads second_reads closures failures proof_acceptance full_port_complete'.split())
 cases.append({'name':'mocked protected main '+fault,'accepted':False,'error':outcome['error']or outcome.get('persistence_error')})
result={'schema':'persistent_string_promotion_final_boundary_review_mocked_lifecycle_v1','source':{'path':str(p),'sha256':source_sha},'source_only':True,'all_dependencies_and_filesystem_mocked':True,'actual_capture_or_resource_observation':False,'full_production_boundary_claimed':False,'cases':cases,'passed':len(cases),'positive':1,'refusal':len(cases)-1,'proof_acceptance':False,'full_port_complete':False}
with(H/'lifecycle-results-reproduction.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:result[k]for k in ('passed','positive','refusal','source_only','full_port_complete')},sort_keys=True))
