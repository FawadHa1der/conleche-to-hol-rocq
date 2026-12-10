"""Independent narrow traversal fixtures; source bytes only, no runtime graph or preparer phase."""
import ast,copy,hashlib,json,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
A=E/'hol-completed-audit-root-preparer-source-v4';D=E/'hol-completed-audit-root-preparer-independent-source-v4'
SOURCE=E/'prepare-hol-completed-audit-root-v4.py';raw=SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='235348cee54bffb1592450097ebe2b42937d2d5bbd1fc6f51a1358639c7124ef'
names={'require','same','ref','nested_refs','nested_control_maps','collect_later_inputs'}
nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign)or isinstance(n,ast.FunctionDef)and n.name in names]
ns={'Path':PurePosixPath,'json':json,'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'selected-pure-V4-traversal','exec'),ns)
opaque=ns['OPAQUE_RETAINED_SOURCE'];assert opaque==json.loads((A/'opaque-retained-source.json').read_text())and len(opaque)==6
source_buffers={}
for p,v in opaque.items():
 b=Path(p).read_bytes();assert hashlib.sha256(b).hexdigest()==v['sha256'];assert json.loads(b)['schema']==v['schema'];source_buffers[p]=b
def data(value):return json.dumps(value,sort_keys=True,separators=(',',':')).encode()
def ref(p,b):return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
class SyntheticSnapshot:
 def __init__(self,buffers):self.buffers=buffers;self.files={};self.reads=[];self.bytes_read={}
 def add(self,path,sha):
  value=ns['ref'](path,sha);p=value['path'];assert p not in self.files or self.files[p]==sha;self.files[p]=sha
 def merge(self,values):
  ns['require'](type(values)is dict,'pin map required')
  for p,h in values.items():self.add(p,h)
 def document(self,value):
  assert type(value)is dict and set(value)=={'path','sha256'};self.add(value['path'],value['sha256'])
  b=self.buffers[value['path']];assert hashlib.sha256(b).hexdigest()==value['sha256'];self.reads.append(value['path']);self.bytes_read[value['path']]=len(b)
  return json.loads(b)
 def json(self,p,h):return self.document({'path':str(p),'sha256':h})
def run(probes,mutate=lambda c:None):
 # The origin descriptors below are deliberately fictional and authenticated
 # against in-memory fixture bytes; source/runtime records are never opened.
 p0=str(C/'fictional-failed-collection.json');p1=str(C/'fictional-failed-receipt.json')
 p2=str(C/'fictional-outcome.json');p3=str(C/'fictional-start.json')
 buffers={p0:data({}),p1:data({'inputs':{},'outputs':{},'evidence_files':{}}),p2:data({}),p3:data({})}
 ns['FAILED_COLLECTION']=ref(p0,buffers[p0]);ns['FAILED_RECEIPT']=ref(p1,buffers[p1])
 cert={k:{'path':str(C/('fictional-stop-'+k+'.json')),'sha256':'a'*64}for k in('original_session_start','missing_session_collection','persisted_outer_outcome','source_launcher','producer_plan','producer_result','producer_ledger','known_lower_bound','root_metadata_observation','independent_recovery_review')}
 cert.update(receipt_refs=[],all_known_launcher_pids=[12574,12577],later_jobs=[{'session_id':82422,'collection':ns['FAILED_COLLECTION'],'outcome':ref(p2,buffers[p2]),'launch_start':ref(p3,buffers[p3]),'receipt_refs':[ns['FAILED_RECEIPT']]}],fictional_source_probes=[])
 for p,b in probes.items():buffers[p]=b;cert['fictional_source_probes'].append(ref(p,b))
 mutate(cert);snapshot=SyntheticSnapshot(buffers)
 result=ns['collect_later_inputs'](snapshot,cert,PurePosixPath(str(C/'fictional-baseline.json')))
 return snapshot,result
checks=[]
def good(name,call):call();checks.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
 try:call()
 except(ValueError,AssertionError,KeyError,TypeError):checks.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('accepted '+name)
def retained(probes):
 s,result=run(probes)
 assert all(s.files[p]==hashlib.sha256(b).hexdigest()and s.bytes_read[p]==len(b)for p,b in probes.items())
 assert set(s.reads)==set(probes)|{str(C/('fictional-'+n+'.json'))for n in('failed-collection','failed-receipt','outcome','start')}
 assert result=={'later_job_count':1,'later_receipt_count':1,'later_session_ids':[82422]}
for i,(p,b)in enumerate(source_buffers.items()):
 good('exact_source_leaf_'+str(i),lambda p=p,b=b:retained({p:b}))
 # A self-consistent new byte hash at the known path is not an exemption.
 changed_bytes=b+b'\n'
 bad('known_path_new_bytes_and_self_consistent_hash_'+str(i),lambda p=p,b=changed_bytes:run({p:b}))
 copied=str(C/('fictional-copy-'+str(i)+'.json'))
 bad('same_exact_bytes_at_other_repository_path_'+str(i),lambda p=copied,b=b:run({p:b}))
good('all_six_source_leaves_retained_without_expansion',lambda:retained(source_buffers))
fields=('checked_files','input_refs','input_pins','late_bound_input_pins','expected_input_sha256')
for field in fields:
 def valid_map(k=field):
  p=str(C/('fictional-valid-'+k+'.json'));leaf=str(C/'fictional-byte-only-input.py');s,_=run({p:data({'schema':'fictional_actual_review',k:{leaf:'b'*64}})});assert s.files[leaf]=='b'*64
 good('ordinary_actual_map_'+field,valid_map)
 for label,value in [('placeholder',{str(C/'fake.py'):'PLACEHOLDER'}),('relative_path',{'relative.py':'a'*64}),('descriptor_shaped',{'path':str(C/'fake.py'),'sha256':'a'*64}),('nested_descriptor_value',{str(C/'fake.py'):{'path':str(C/'other.py'),'sha256':'a'*64}}),('boolean_digest',{str(C/'fake.py'):True})]:
  p=str(C/('fictional-bad-'+field+'-'+label+'.json'));b=data({'schema':'fictional_actual_review',field:value})
  bad('actual_'+field+'_'+label,lambda p=p,b=b:run({p:b}))
for filename in('root-disposition-template.json','source-candidate-v999.json'):
 p=str(C/'fictional-unapproved'/filename);b=data({'schema':next(iter(opaque.values()))['schema'],'checked_files':{str(C/'fake.py'):'PLACEHOLDER'}})
 bad('basename_and_schema_do_not_authorize_'+filename,lambda p=p,b=b:run({p:b}))
p=str(C/'fictional-runtime-control.json');b=data({'schema':'fictional_actual_review','child':{'path':'relative-source.py','sha256':'a'*64}})
bad('relative_runtime_descriptor_still_refused',lambda:run({p:b}))
bad('known_failed_job_cannot_be_omitted',lambda:run({},lambda c:c.update(later_jobs=[])))
bad('known_failed_control_PID_cannot_be_omitted',lambda:run({},lambda c:c.update(all_known_launcher_pids=[12574])))
assert SOURCE.read_bytes()==raw
result={'schema':'hol_completed_audit_root_preparer_independent_pure_checks_v4','source_sha256':hashlib.sha256(raw).hexdigest(),
 'checks':checks,'positive':sum(c['expected']=='pass'for c in checks),'refusal':sum(c['expected']=='refusal'for c in checks),
 'source_fixture_pins':{p:hashlib.sha256(b).hexdigest()for p,b in source_buffers.items()},
 'origin_records_and_descriptors_are_explicitly_fictional':True,'full_recovery_certificate_validation_tested':False,
 'actual_runtime_metadata_read':False,'preparer_main_loader_guard_process_resource_or_auditor_executed':False,
 'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'independent-pure-results.json').open('x')as f:json.dump(result,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({k:result[k]for k in('source_sha256','positive','refusal','actual_runtime_metadata_read')}))
