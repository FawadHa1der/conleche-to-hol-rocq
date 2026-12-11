"""Owned tiny fictional bytes only; never opens real archive/part/native inputs."""
import ast,copy,gzip,hashlib,io,json,sys,tarfile
from pathlib import Path
H=Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-recovery-gate-source-v13/historical-representation-source-v1')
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
def encoded(value):return (json.dumps(value,sort_keys=True)+'\n').encode()
def fixture(ns,verifier,variant='success'):
 whole=b'owned tiny historical whole payload';whole_path='/owned/whole.tar.gz';member='generation/compiled/owned.json';logical='/owned/failed/compiled/owned.json';payload=b'owned historical marker'
 output=io.BytesIO()
 with tarfile.open(fileobj=output,mode='w',format=tarfile.PAX_FORMAT)as archive:
  info=tarfile.TarInfo(member);info.size=len(payload);info.mode=0o644;info.uid=0;info.gid=0;info.mtime=1;info.pax_headers={'mtime':'1'};archive.addfile(info,io.BytesIO(payload))
 tarbytes=output.getvalue();compressed=gzip.compress(tarbytes,mtime=0)
 inventory={member:{'path':logical,'kind':'file','size':len(payload),'sha256':sha(payload),'mode':0o100644,'uid':0,'gid':0,'mtime_ns':10**9}}
 buffers={};pins={}
 def put(path,raw):buffers[path]=raw;pins[path]=sha(raw);return {'path':path,'sha256':sha(raw)}
 anchor=put('/owned/anchor.bin',b'owned physical anchor')
 part=put('/owned/part-000',whole);part['bytes']=len(whole)
 archive_ref=put('/owned/archive.gz',compressed);archive_ref['bytes']=len(compressed)
 inv=put('/owned/inventory.json',encoded(inventory));after=put('/owned/inventory-after.json',encoded(inventory))
 logical_map={logical:sha(payload),anchor['path']:anchor['sha256']};record=put('/owned/record.json',encoded({'declared':logical_map}))
 observation=put('/owned/observation.json',b'{}\n');capsule={'refs':{'root_evidence_observation':observation},'schema':'owned_tiny_capsule'};capsule_ref=put('/owned/capsule.json',encoded(capsule))
 if variant=='success':body="return {'schema':'owned_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'checked':True}"
 elif variant=='exception':body="raise RuntimeError('retained callback exception', raw)"
 elif variant=='alias':body="return {'schema':'owned_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'forbidden':raw}"
 else:raise AssertionError(variant)
 post=("def validate(capsule,buffers):\n raw=buffers["+repr(whole_path)+"]\n assert type(raw)is bytes and raw=="+repr(whole)+"\n "+body+'\n').encode();post_ref=put('/owned/post.py',post)
 captured={anchor['path']:anchor['sha256'],observation['path']:observation['sha256'],whole_path:sha(whole)}
 tag='failed48634.declared_raw'
 policy={'physical_limits':{'max_files':16384,'max_leaf_bytes':256*2**20,'max_total_bytes':2**31},
  'provider_budget':{'permanent_index_reserve_bytes':16*2**20,'operation_work_reserve_bytes':48*2**20,'max_metadata_result_bytes':2**20},
  'required_physical_base':dict(pins),'whole_witness_operation_tags':['historical.checked_map','retained_guard.file','materializer.historical_map'],
  'whole_representations':{whole_path:{'whole':{'path':whole_path,'sha256':sha(whole),'bytes':len(whole)},'parts':[part]}},
  'fixed_post_replay':{'source':post_ref,'whole_path':whole_path,'operation_tag':'owned.fixed.post','expected_result_schema':'owned_tiny_post_result','capsule_ref':capsule_ref,'capsule_canonical_sha256':sha(canon(capsule)),'logical_captured_map_canonical_sha256':sha(canon(captured)),'logical_captured_map_count':len(captured),'root_observation':observation},
  'G7':{'archive':archive_ref,'inventory_before':inv,'inventory_after':after,'stream_policy':{'archive_sha256':sha(compressed),'archive_bytes':len(compressed),'expected_inventory_members':1,'regular_bytes':len(payload),'exact_end_padding':len(tarbytes)-2048,'max_uncompressed_bytes':len(tarbytes)},
   'selected_logical_obligations':{logical:{'sha256':sha(payload),'bytes':len(payload),'member':member}},'map_contexts':{tag:{'source_record':record,'source_field':'declared','logical_map_canonical_sha256':sha(canon(logical_map)),'logical_map_entry_count':len(logical_map),'selected_paths':[logical]}}}}
 owner=ns['_OperationBudget'](pins,buffers,policy);provider=ns['_Provider'](owner,verifier)
 return {'owner':owner,'provider':provider,'pins':pins,'buffers':buffers,'policy':policy,'tag':tag,'record':record,'map':logical_map,'logical':logical,'whole':whole,'whole_path':whole_path,'capsule':capsule,'captured':captured,'physical_captured':{p:h for p,h in captured.items()if p!=whole_path}}
def main():
 assert len(sys.argv)==3
 source=Path(sys.argv[1]).read_bytes();ns={'__name__':'_owned_tiny_provider_fixture'};exec(compile(source,'<owned-provider-source>','exec'),ns)
 stream=H/'stream-verifier/stream_verifier.py';stream_raw=stream.read_bytes();assert sha(stream_raw)=='4885f3d5528ffae7a1d2df19ec4b14270977c63fe1e24911ee72ba8f35127f48'
 vn={'__name__':'_owned_tiny_stream_fixture'};exec(compile(stream_raw,'<fixed-pure-verifier-source>','exec'),vn);verify=vn['verify_archive']
 def make(variant='success',phase='guard.validate'):
  f=fixture(ns,verify,variant);f['provider'].begin_phase(phase);return f
 def replay(f):return f['provider'].fixed_post_replay(f['capsule'],f['physical_captured'],f['captured'])
 def mapcheck(f):
  scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);view=scope.represented_refs
  check('exact represented subset',dict(view)=={f['logical']:f['map'][f['logical']]})
  reject('read-only represented view',lambda:view.__setitem__('x','y'))
  witness=scope.file(f['logical'],f['map'][f['logical']]);check('member witness historical-only',witness['current_filesystem_identity']is False and witness['usable_as_origin']is False)
  summary=scope.finish();check('all represented coverage',summary['complete_represented_coverage']is True and summary['represented_count']==1)
  check('finished view invalidated',dict(view)=={});reject('finished scope reused',lambda:scope.represented_refs)
 f=make(phase='materializer.prepare');p=f['provider'];o=f['owner']
 w=p.whole_file('historical.checked_map',f['whole_path'],sha(f['whole']));check('whole digest witness has no bytes',w['concatenated_whole_digest_verified']is True and o._derived is None)
 mapcheck(f);r=replay(f);check('real bytes reached fixed tiny validator',r['checked']is True)
 check('normal replay releases derived/work',o._derived is None and o.accounting()['derived_whole_reserved_bytes']==0 and o.accounting()['operation_work_reserved_bytes']==0)
 first=p.finish_phase();check('prepare phase recorded',first['phases']['materializer.prepare']['completed']is True)
 check('exact immutable object map reuse',p.assert_same_physical_map(f['pins'],f['buffers'])['same_physical_map_and_byte_objects'])
 p.begin_phase('materializer.validate');mapcheck(f);replay(f);second=p.finish_phase()
 check('distinct prepare+validate summaries preserved',set(second['phases'])=={'materializer.prepare','materializer.validate'})
 check('scope summaries deterministic across phases',second['phases']['materializer.prepare']['maps']==second['phases']['materializer.validate']['maps'])
 check('G7 retained cache metadata-only',o._verified_g7['member_payload_cache_bytes']==0 and o._verified_g7['archive_or_member_bytes_returned']is False)
 reject('no third phase/reset',lambda:p.begin_phase('guard.validate'))
 different=dict(f['buffers']);different['/owned/anchor.bin']=bytes(bytearray(different['/owned/anchor.bin']))
 reject('equal but different byte objects rejected',lambda:p.assert_same_physical_map(f['pins'],different))
 for variant in ('exception','alias'):
  f=make(variant);o=f['owner'];p=f['provider'];held=None
  try:replay(f)
  except BaseException as error:held=error
  check('held failure exists '+variant,held is not None and held.__traceback__ is not None)
  check('same derived whole stays charged '+variant,o._derived is not None and o.accounting()['poisoned']is True and o.accounting()['derived_whole_reserved_bytes']==len(f['whole']))
  held_buffer=o._derived;charge=o.accounting()['charged_bytes']
  if variant=='exception':check('retained exception aliases same charged bytes',held.args[1]is held_buffer)
  for name,call in [('replay',lambda:replay(f)),('whole',lambda:p.whole_file('historical.checked_map',f['whole_path'],sha(f['whole']))),('map',lambda:p.open_g7_map(f['tag'],f['record'],f['map'])),('replacement-private',lambda:ns['_Provider'](o,verify)),('replacement-public',lambda:ns['make_provider'](o,stream_raw)),('phase',lambda:p.begin_phase('materializer.validate')),('reuse',lambda:p.assert_same_physical_map(f['pins'],f['buffers'])),('summary',p.summary)]:
   reject('poison blocks '+variant+' '+name,call)
  check('reentry never releases poison charge '+variant,o._derived is held_buffer and o.accounting()['charged_bytes']==charge)
 for label,edit in [('map omission',lambda f:f['map'].pop('/owned/anchor.bin')),('map digest mismatch',lambda f:f['map'].__setitem__(f['logical'],'0'*64)),('wrong source',lambda f:f['record'].__setitem__('sha256','0'*64))]:
  f=make();edit(f);reject(label,lambda:f['provider'].open_g7_map(f['tag'],f['record'],f['map']));check(label+' poisons owner',f['owner'].accounting()['poisoned'])
 f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);reject('missing scope visit',scope.finish);check('scope failure retained',f['owner']._scope is scope and f['owner'].accounting()['poisoned'])
 f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);scope.file(f['logical'],f['map'][f['logical']]);reject('duplicate scope visit',lambda:scope.file(f['logical'],f['map'][f['logical']]))
 f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);reject('post reconstruction cannot overlap map scope',lambda:replay(f));check('scope overlap poisons',f['owner'].accounting()['poisoned'])
 f=make();scope=f['provider'].open_g7_map(f['tag'],f['record'],f['map']);w=f['provider'].whole_file('historical.checked_map',f['whole_path'],sha(f['whole']));check('digest-only whole witness may overlap scope',w['ordered_parts_verified']is True and f['owner']._scope is scope and f['owner']._derived is None)
 f=make();bad=copy.deepcopy(f['capsule']);bad['schema']='replay';reject('fixed capsule replay mismatch',lambda:f['provider'].fixed_post_replay(bad,f['physical_captured'],f['captured']))
 f=make();bad=dict(f['physical_captured']);bad[f['whole_path']]=sha(f['whole']);reject('whole cannot enter physical captured cache',lambda:f['provider'].fixed_post_replay(f['capsule'],bad,f['captured']))
 f=make();bad=dict(f['pins']);bad['/owned/anchor.bin']='0'*64;reject('owner rejects corrupt physical pin',lambda:ns['_OperationBudget'](bad,f['buffers'],f['policy']))
 reject('public factory rejects fixture policy',lambda:ns['create_owner'](f['pins'],f['buffers']))
 f=make();owner=f['owner'];owner._physical_bytes=2**31-owner._index-owner._work_limit-len(f['whole'])+1
 reject('one-byte over derived allocation cap before join',lambda:replay(f));check('preallocation refusal has no derived bytes',owner._derived is None and owner._derived_charge==0)
 f=make();owner=f['owner'];owner._physical_bytes=2**31-owner._index-owner._work_limit-len(f['whole']);check('exact derived allocation boundary passes',replay(f)['checked']is True)
 f=make();badpolicy=copy.deepcopy(f['policy']);badpolicy['provider_budget']['permanent_index_reserve_bytes']=2**31
 reject('construction reserve refuses before index traversal',lambda:ns['_OperationBudget'](f['pins'],f['buffers'],badpolicy))
 reject('object traversal reserve enforced',lambda:ns['_object_bytes']({'x':list(range(1000))},100))
 for raw in (b'{"x":1,"x":2}',b'{"x":1e999}',b'{"x":NaN}'):
  reject('strict JSON rejects '+raw.decode(),lambda v=raw:ns['_json'](v))
 class Physical:
  def __init__(self,f):self.f=f;self.calls=[]
  def bind(self,*a,**kw):self.calls.append(('bind',a,kw));return None
  def file(self,path,expected):self.calls.append(('file',path,expected));return expected
  def raw(self,ref):return self.f['buffers'][ref['path']]
  def doc(self,ref):return json.loads(self.raw(ref))
  def json(self,path,expected):return self.doc({'path':path,'sha256':expected})
 f=make();base=Physical(f);reader=ns['HistoricalReader'](f['provider'],base,'retained_guard.file')
 check('whole file returns checked SHA',reader.file(f['whole_path'],sha(f['whole']))==sha(f['whole']))
 check('whole bind false returns None',reader.bind(f['whole_path'],sha(f['whole']),retain=False)is None)
 reject('logical whole retain true refuses',lambda:reader.bind(f['whole_path'],sha(f['whole']),retain=True))
 check('physical bind delegates unchanged flags',reader.bind('/owned/anchor.bin',f['pins']['/owned/anchor.bin'],retain=True,gate=True)is None and base.calls[-1][2]=={'retain':True,'gate':True})
 reject('logical whole raw denied',lambda:reader.raw({'path':f['whole_path'],'sha256':sha(f['whole'])}))
 reject('logical G7 raw denied',lambda:reader.raw({'path':f['logical'],'sha256':f['map'][f['logical']]}))
 report={'schema':'promotion_v13_provider_owned_tiny_fixture_v1','selected_provider':{'path':sys.argv[1],'sha256':sha(source)},'stream_verifier_sha256':sha(stream_raw),'checks_passed':len(checks),'checks':checks,
  'private_generic_core_tested_with_owned_tiny_policy':True,'public_real_policy_and_source_hash_gates_unchanged':True,'synthetic_counter_used_for_exact2GiB_arithmetic_boundary_only':True,
  'actual_project_archive_part_or_native_payload_read':False,'production_entrypoints_executed_with_actual_inputs':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=encoded(report);dest=Path(sys.argv[2]);assert dest.is_relative_to(H)
 with dest.open('xb')as f:f.write(raw)
 print(json.dumps({'checks':len(checks),'report_sha256':sha(raw),'provider_sha256':sha(source),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
