"""Private-core tiny fixtures only. No real archive/part/native payload read."""
import ast,copy,hashlib,json,sys
from pathlib import Path
H=Path(__file__).parent
checks=[]
def check(name,value):
 if not value:raise AssertionError(name)
 checks.append(name)
def reject(name,call):
 try:call()
 except (ValueError,KeyError,TypeError,AssertionError,AttributeError):checks.append(name);return
 raise AssertionError('negative accepted: '+name)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def canon(value):return json.dumps(value,sort_keys=True,separators=(',',':')).encode()
def main():
 assert len(sys.argv)==3
 source=Path(sys.argv[1]).read_bytes();ns={'__name__':'_owned_provider_v3'};exec(compile(source,'<owned-provider-source>','exec'),ns)
 stream=(H/'stream-verifier/stream_verifier.py').read_bytes();assert sha(stream)=='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
 vn={'__name__':'_owned_stream'};exec(compile(stream,'<fixed-stream-source>','exec'),vn);verify=vn['verify_archive']
 # Reuse only our immutable tiny-byte constructor, adding closed map authority
 # before owner creation. This never changes the public fixed-policy factories.
 old=(H/'test-provider-v2.py').read_text();prefix=old[:old.index('def main():')]
 needle=" owner=ns['_OperationBudget'](pins,buffers,policy);provider=ns['_Provider'](owner,verifier)"
 assert prefix.count(needle)==1
 extra=""" whole_map={whole_path:sha(whole),anchor['path']:anchor['sha256']};whole_record=put('/owned/whole-record.json',encoded({'checked_files':whole_map}))
 expected={'schema':'owned_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'checked':True}
 expected_ref=put('/owned/expected-result.json',encoded(expected))
 policy['fixed_post_replay']['expected_result']=expected_ref
 policy['fixed_post_replay']['expected_result_canonical_sha256']=sha(canon(expected))
 policy['provider_budget']['max_metadata_result_bytes']=131072
 policy['provider_budget']['max_accounting_exports']=128
 policy['provider_budget']['max_accounting_export_owned_bytes']=8192
 policy['provider_budget']['max_retained_metadata_exports']=8
 cp=put('/owned/capture-plan.json',encoded({'input_refs':{anchor['path']:anchor['sha256'],whole_path:sha(whole)}}))
 cr=put('/owned/capture-plan-review.json',b'{}')
 captured[cp['path']]=cp['sha256'];captured[cr['path']]=cr['sha256']
 policy['fixed_post_replay']['capture_plan']=cp;policy['fixed_post_replay']['capture_plan_review']=cr
 policy['fixed_post_replay']['logical_captured_map_count']=len(captured);policy['fixed_post_replay']['logical_captured_map_canonical_sha256']=sha(canon(captured))
 policy['required_physical_base']=dict(pins)
 del policy['whole_witness_operation_tags']
 policy['fixed_post_replay']['source_authorities']=[post_ref]
 policy['whole_map_contexts']={}
 for wt,phases in [('helper.bundle_checks.guard_validate_peer',['materializer.prepare','materializer.validate','guard.validate']),('mat.portable_decoder_job.recipe_inputs',['materializer.prepare'])]:
  policy['whole_map_contexts'][wt]={'source_record':whole_record,'source_field':'checked_files','logical_map_entry_count':len(whole_map),'logical_map_canonical_sha256':sha(canon(whole_map)),'represented_refs':{whole_path:sha(whole)},'source_authorities':[post_ref],'required_phases':phases}
"""
 prefix=prefix.replace(needle,extra+needle)
 fn={'__name__':'_owned_fixture_constructor'};exec(compile(prefix,'<owned-fixture-constructor>','exec'),fn)
 def make(variant='success',phase='guard.validate'):
  f=fn['fixture'](ns,verify,variant);f['provider'].begin_phase(phase);return f
 def replay(f):return f['provider'].fixed_post_replay(f['capsule'],f['physical_captured'],f['captured'])
 def g7(f):
  scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);view=scope.represented_refs
  check('G7 exact immutable selected subset',dict(view)=={f['logical']:f['map'][f['logical']]})
  reject('G7 mappingproxy immutable',lambda:view.__setitem__('x','y'))
  witness=scope.file(f['logical'],f['map'][f['logical']]);check('G7 file returns existing checked SHA',witness==f['map'][f['logical']])
  result=scope.finish();check('G7 complete coverage',result['complete_represented_coverage']is True)
  check('G7 view cleared after finish',dict(view)=={});reject('G7 scope closed',lambda:scope.represented_refs)
 def wholeref(f,tag):return f['policy']['whole_map_contexts'][tag]['source_record']
 def wholemap(f,tag):return json.loads(f['buffers'][wholeref(f,tag)['path']])['checked_files']
 def openscope(f,tag='helper.bundle_checks.guard_validate_peer'):
  return f['provider'].open_whole_map(tag,wholeref(f,tag),wholemap(f,tag))
 def hol(f,tag):
  scope=openscope(f,tag);view=scope.represented_refs
  check('HOL exact immutable selected subset',dict(view)=={f['whole_path']:sha(f['whole'])})
  reject('HOL mappingproxy immutable',lambda:view.__setitem__('x','y'))
  witness=scope.file(f['whole_path'],sha(f['whole']));check('HOL file returns checked SHA only',witness==sha(f['whole']))
  result=scope.finish();check('HOL complete coverage',result['complete_represented_coverage']is True and result['represented_count']==1)
  check('HOL view cleared',dict(view)=={});reject('HOL closed scope rejects',lambda:scope.represented_refs)
 def allmaps(f):
  g7(f)
  for tag,spec in sorted(f['policy']['whole_map_contexts'].items()):
   if f['owner']._phase in spec['required_phases']:hol(f,tag)
 f=make(phase='materializer.prepare');p=f['provider'];o=f['owner']
 check('begin authenticates fixed whole without derived buffer',o._phases[o._phase]['whole_refs']=={f['whole_path']:sha(f['whole'])}and o._derived is None and o._work==0)
 allmaps(f);check('fixed tiny validator receives real bytes',replay(f)['checked']is True)
 check('normal replay releases derived/work',o._derived is None and o._derived_charge==0 and o._work==0)
 first=p.finish_phase();check('prepare complete',first['phases']['materializer.prepare']['completed']is True)
 check('same object map reuses owner',p.assert_same_physical_map(f['pins'],f['buffers'])['same_physical_map_and_byte_objects'])
 p.begin_phase('materializer.validate');allmaps(f);replay(f);second=p.finish_phase()
 check('two distinct phases preserved',list(second['phases'])==['materializer.prepare','materializer.validate'])
 check('validate only requires helper HOL map',list(second['phases']['materializer.validate']['whole_maps'])==['helper.bundle_checks.guard_validate_peer'])
 check('G7 summary independent of phase',second['phases']['materializer.prepare']['maps']==second['phases']['materializer.validate']['maps'])
 check('logical whole coverage deterministic',second['phases']['materializer.prepare']['whole_refs']==second['phases']['materializer.validate']['whole_refs'])
 reject('no third phase/reset',lambda:p.begin_phase('guard.validate'))
 different=dict(f['buffers']);different['/owned/anchor.bin']=bytes(bytearray(different['/owned/anchor.bin']))
 reject('equal different byte-object map rejected',lambda:p.assert_same_physical_map(f['pins'],different))
 for variant in ('exception','alias'):
  f=make(variant);o=f['owner'];p=f['provider'];held=None
  try:replay(f)
  except BaseException as error:held=error
  check('failure traceback retained '+variant,held is not None and held.__traceback__ is not None)
  buf=o._derived;charge=o.accounting()['charged_bytes']
  check('same derived whole charged '+variant,buf is not None and o._poisoned and o._derived_charge==len(f['whole'])and o._work==o._work_limit)
  if variant=='exception':check('exception holds same charged whole',held.args[1]is buf)
  for name,call in [('replay',lambda:replay(f)),('whole map',lambda:openscope(f)),('G7 map',lambda:p.open_g7_map(f['tag'],f['record'],f['map'])),('replacement private',lambda:ns['_Provider'](o,verify)),('replacement public',lambda:ns['make_provider'](o,stream)),('phase',lambda:p.begin_phase('materializer.validate')),('reuse',lambda:p.assert_same_physical_map(f['pins'],f['buffers'])),('summary',p.summary)]:reject('shared poison blocks '+variant+' '+name,call)
  check('poison accounting never released '+variant,o._derived is buf and o.accounting()['charged_bytes']==charge)
 for kind in ('G7','HOL'):
  for mutation in ('omission','digest','source','tag'):
   f=make();tag=f['tag']if kind=='G7'else'helper.bundle_checks.guard_validate_peer';ref=copy.deepcopy(f['record']if kind=='G7'else wholeref(f,tag));mapping=dict(f['map']if kind=='G7'else wholemap(f,tag))
   if mutation=='omission':mapping.pop('/owned/anchor.bin')
   elif mutation=='digest':mapping[next(iter(mapping))]='0'*64
   elif mutation=='source':ref['sha256']='0'*64
   else:tag='arbitrary'
   method=f['provider'].open_g7_map if kind=='G7'else f['provider'].open_whole_map
   reject(kind+' exact '+mutation,lambda:method(tag,ref,mapping));check(kind+' mismatch poisons '+mutation,f['owner']._poisoned)
  f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map'])if kind=='G7'else openscope(f)
  reject(kind+' missing represented visit',scope.finish);check(kind+' failed scope retained',f['owner']._scope is scope and f['owner']._poisoned)
  f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map'])if kind=='G7'else openscope(f);path=f['logical']if kind=='G7'else f['whole_path'];digest=f['map'][path]if kind=='G7'else sha(f['whole']);scope.file(path,digest)
  reject(kind+' duplicate represented visit',lambda:scope.file(path,digest))
  f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map'])if kind=='G7'else openscope(f)
  reject(kind+' no overlapping post replay',lambda:replay(f));check(kind+' overlap retained work accounting',f['owner']._poisoned and f['owner']._work==f['owner']._work_limit)
 f=make();reject('prepare-only HOL map rejected in guard',lambda:openscope(f,'mat.portable_decoder_job.recipe_inputs'))
 f=make();g7(f);replay(f);reject('missing exact whole map refuses completion',f['provider'].finish_phase)
 f=make();bad=copy.deepcopy(f['capsule']);bad['schema']='replay';reject('fixed capsule mismatch',lambda:f['provider'].fixed_post_replay(bad,f['physical_captured'],f['captured']))
 f=make();bad=dict(f['physical_captured']);bad[f['whole_path']]=sha(f['whole']);reject('whole forbidden in physical captured',lambda:f['provider'].fixed_post_replay(f['capsule'],bad,f['captured']))
 f=make();reject('public real policy refuses tiny policy',lambda:ns['create_owner'](f['pins'],f['buffers']))
 f=make();o=f['owner'];o._physical_bytes=2**31-o._index-o._work_limit-len(f['whole'])+1
 reject('one-byte-over allocation refuses before join',lambda:replay(f));check('no derived bytes on capacity refusal',o._derived is None and o._derived_charge==0)
 f=make();o=f['owner'];o._physical_bytes=2**31-o._index-o._work_limit-len(f['whole']);check('exact capacity arithmetic passes',replay(f)['checked']is True)
 reject('measurement traversal peak guard',lambda:ns['_object_bytes']({'x':list(range(1000))},100))
 for raw in (b'{"x":1,"x":2}',b'{"x":1e999}',b'{"x":NaN}'):reject('strict JSON '+raw.decode(),lambda v=raw:ns['_json'](v))
 class Snapshot:
  def __init__(self,f):self.f=f;self.calls=[]
  def file(self,path,expected):self.calls.append(('file',path,expected));return expected
  def read(self,path,expected):self.calls.append(('read',path,expected));return self.f['buffers'][path]
  def lines(self,path):self.calls.append(('lines',path));return self.f['buffers'][path].decode().splitlines()
  def raw(self,ref):self.calls.append(('raw',ref));return self.f['buffers'][ref['path']]
  def doc(self,ref):self.calls.append(('doc',ref));return json.loads(self.f['buffers'][ref['path']])
  def json(self,path,expected):self.calls.append(('json',path,expected));return json.loads(self.f['buffers'][path])
 class BoundOnly:
  def __init__(self,f):self.f=f;self.calls=[]
  def bind(self,*args,**kwargs):self.calls.append(('bind',args,kwargs));return None
  def json(self,path,expected):self.calls.append(('json',path,expected));return json.loads(self.f['buffers'][path])
 for form in ('file','bind'):
  f=make();base=Snapshot(f)if form=='file'else BoundOnly(f);scope=openscope(f);reader=scope.reader(base)
  if form=='file':check('whole file returns SHA',reader.file(f['whole_path'],sha(f['whole']))==sha(f['whole']))
  else:check('whole explicit nonretain bind returns None',reader.bind(f['whole_path'],sha(f['whole']),retain=False,gate=False)is None)
  check('whole witness does not fake physical observation',base.calls==[])
  check('reader file capability preserves physical interface',hasattr(reader,'file')==(form=='file'))
  if form=='file':
   for method in ('file','read'):getattr(reader,method)('/owned/anchor.bin',f['pins']['/owned/anchor.bin']);check('physical '+method+' delegates',base.calls[-1][0]==method)
   reader.lines('/owned/anchor.bin');check('physical one-argument lines delegates',base.calls[-1]==('lines','/owned/anchor.bin'))
   reader.doc(f['record']);check('physical doc delegates',base.calls[-1][0]=='doc')
   reader.raw(f['record']);check('physical raw delegates',base.calls[-1][0]=='raw')
  else:
   reader.bind('/owned/anchor.bin',f['pins']['/owned/anchor.bin'],retain=True,gate=True);check('physical bind flags preserved',base.calls[-1][2]=={'retain':True,'gate':True})
  reader.json(f['record']['path'],f['record']['sha256']);check('physical '+form+' json delegates',base.calls[-1][0]=='json');scope.finish()
 for flags in ({},{'retain':True},{'retain':False,'gate':True},{'retain':0},{'retain':False,'other':False}):
  f=make();reader=openscope(f).reader(BoundOnly(f));reject('whole bind closed flags '+repr(flags),lambda:reader.bind(f['whole_path'],sha(f['whole']),**flags))
 for method in ('read','lines','json','raw','doc'):
  f=make();reader=openscope(f).reader(Snapshot(f));ref={'path':f['whole_path'],'sha256':sha(f['whole'])}
  reject('whole '+method+' remains forbidden',lambda:getattr(reader,method)(ref)if method in('raw','doc')else getattr(reader,method)(ref['path'])if method=='lines'else getattr(reader,method)(ref['path'],ref['sha256']))
 f=make();first_result=replay(f);check('returned post metadata retained under permanent accounting',f['owner']._exports[0]is first_result and f['owner'].accounting()['retained_metadata_export_count']==1)
 reject('post cannot repeat in same phase',lambda:replay(f));check('replay refusal retains first returned metadata',f['owner']._exports[0]is first_result and f['owner']._poisoned)
 f=make();snapshots=[f['provider'].summary()for _ in range(8)];check('finite summary exports permanently retained',len(f['owner']._exports)==8 and all(a is b for a,b in zip(snapshots,f['owner']._exports)))
 reject('ninth metadata export rejected',f['provider'].summary);check('export exhaustion poisons with work retained',f['owner']._poisoned and f['owner']._work==f['owner']._work_limit)
 for badpath in ('/','/owned/a\\b','/owned/a\x00b'):
  reject('strict canonical path '+repr(badpath),lambda p=badpath:ns['_path'](p))
 for kind in ('G7','HOL','fixed-post'):
  f=make();calls=[];original=ns['_canon']
  def observed(value):calls.append(value);return original(value)
  if kind=='G7':mapping=dict(f['map']);mapping['/owned/foreign-\U0001f600']=mapping.pop('/owned/anchor.bin');call=lambda:f['provider'].open_g7_map(f['tag'],f['record'],mapping)
  elif kind=='HOL':tag='helper.bundle_checks.guard_validate_peer';mapping=wholemap(f,tag);mapping['/owned/foreign-\U0001f600']=mapping.pop('/owned/anchor.bin');call=lambda:f['provider'].open_whole_map(tag,wholeref(f,tag),mapping)
  else:mapping=dict(f['captured']);mapping['/owned/foreign-\U0001f600']=mapping.pop('/owned/anchor.bin');call=lambda:f['provider'].fixed_post_replay(f['capsule'],f['physical_captured'],mapping)
  ns['_canon']=observed
  try:reject('foreign map refused before encoding '+kind,call);check('no canonical encoder reached '+kind,calls==[])
  finally:ns['_canon']=original
 f=make();records=[f['owner'].accounting()for _ in range(128)];check('finite accounting outputs permanently retained',len(f['owner']._accounting_exports)==128 and all(a is b for a,b in zip(records,f['owner']._accounting_exports)))
 reject('129th accounting output rejected',f['owner'].accounting)
 f=make();g7(f);reject('duplicate completed G7 tag refused before new scope',lambda:f['provider'].open_g7_map(f['tag'],f['record'],f['map']));check('duplicate G7 poisons retained phase',f['owner']._poisoned and len(f['owner']._phases['guard.validate']['maps'])==1)
 f=make();reports=[f['provider'].assert_same_physical_map(f['pins'],f['buffers'])for _ in range(4)];check('identity return graphs finitely retained',all(a is b for a,b in zip(reports,f['owner']._identity_exports)))
 reject('fifth identity metadata export refused',lambda:f['provider'].assert_same_physical_map(f['pins'],f['buffers']))
 check('local verifier class methods retained in permanent index',any(type(value).__name__=='function'for value in f['provider']._namespace_index['_retained_local_class_members']))
 report={'schema':'promotion_v13_provider_closed_scope_tiny_fixtures_v1','source':{'path':sys.argv[1],'sha256':sha(source)},'checks':checks,'checks_passed':len(checks),'actual_archive_part_native_payload_read':False,'public_real_entry_executed_with_actual_inputs':False,'private_tiny_policy_only':True,'synthetic_counter_for_capacity_boundary_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 dest=Path(sys.argv[2]);assert dest.is_relative_to(H);raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
 with dest.open('xb')as out:out.write(raw)
 print(json.dumps({'checks':len(checks),'source_sha256':sha(source),'report_sha256':sha(raw),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
