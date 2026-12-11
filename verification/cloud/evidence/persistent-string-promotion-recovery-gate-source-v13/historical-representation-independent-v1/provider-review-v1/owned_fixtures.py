"""Independent owned fictional buffers; no filesystem or production entrypoints."""
import gzip,hashlib,io,json,tarfile
TAGS=('failed48634.declared_inputs','failed48634.declared_raw','archive87576.source_root_checked','archive87576.source_peer_checked','archive87576.root_actual_checked','archive87576.expected_inputs','failed48634.final_peer_checked')
W1='helper.bundle_checks.guard_validate_peer'
W2='mat.portable_decoder_job.recipe_inputs'
def sha(raw):return hashlib.sha256(raw).hexdigest()
def enc(obj):return (json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n').encode()
def canon(obj):return json.dumps(obj,sort_keys=True,separators=(',',':')).encode()
def fixture(ns,verifier_raw,variant='success'):
 buffers={};pins={}
 def put(path,raw):
  buffers[path]=raw;pins[path]=sha(raw)
  return {'path':path,'sha256':pins[path]}
 anchor=put('/fictional/current/source.txt',b'owned physical line\n')
 data=put('/fictional/original583/data.json',enc({'owned':True}))
 authority=put('/fictional/authority.json',enc({'fixture':'independent'}))
 whole=b'independent failed whole';whole2=b'independent successful whole'
 wp='/fictional/failed-whole.gz';wp2='/fictional/success-whole.gz'
 part=put('/fictional/failed.part-000',whole);part['bytes']=len(whole)
 part2=put('/fictional/success.part-000',whole2);part2['bytes']=len(whole2)
 logical='/fictional/g7/member.vo';member='generation/member.vo';payload=b'independent selected historical member'
 out=io.BytesIO()
 with tarfile.open(fileobj=out,mode='w',format=tarfile.PAX_FORMAT)as tar:
  ti=tarfile.TarInfo(member);ti.size=len(payload);ti.mode=0o640;ti.uid=3;ti.gid=4;ti.mtime=1;ti.pax_headers={'mtime':'1.000000009'}
  tar.addfile(ti,io.BytesIO(payload))
 tarraw=out.getvalue();gz=gzip.compress(tarraw,mtime=0)
 if variant=='bad_crc':
  bad=bytearray(gz);bad[-8]^=1;gz=bytes(bad)
 inventory={member:{'path':logical,'kind':'file','size':len(payload),'sha256':sha(payload),'mode':0o100640,'uid':3,'gid':4,'mtime_ns':1000000009}}
 ar=put('/fictional/g7.gz',gz);ar['bytes']=len(gz)
 before=put('/fictional/inventory-before.json',enc(inventory));after=put('/fictional/inventory-after.json',enc(inventory))
 mapping={logical:sha(payload),anchor['path']:anchor['sha256']}
 contexts={};maps={}
 for index,tag in enumerate(TAGS):
  ref=put('/fictional/context-'+str(index)+'.json',enc({'checked_files':mapping}))
  contexts[tag]={'source_record':ref,'source_field':'checked_files','logical_map_canonical_sha256':sha(canon(mapping)),'logical_map_entry_count':len(mapping),'selected_paths':[logical]}
  maps[tag]=dict(mapping)
 whole_contexts={};whole_maps={}
 for tag,path,h,phases in ((W1,wp,sha(whole),['materializer.prepare','materializer.validate','guard.validate']),(W2,wp2,sha(whole2),['materializer.prepare'])):
  wm={path:h,anchor['path']:anchor['sha256'],data['path']:data['sha256']}
  ref=put('/fictional/'+('whole-helper'if tag==W1 else'whole-mat')+'.json',enc({'checked_files':wm}))
  whole_contexts[tag]={'source_record':ref,'source_field':'checked_files','logical_map_canonical_sha256':sha(canon(wm)),'logical_map_entry_count':len(wm),'represented_refs':{path:h},'source_authorities':[authority],'required_phases':phases}
  whole_maps[tag]=wm
 observation=put('/fictional/root-observation.json',enc({'owned':True}))
 capsule={'refs':{'root_evidence_observation':observation},'schema':'independent_tiny_capsule','owned_flag':False}
 capsule_ref=put('/fictional/capsule.json',enc(capsule))
 cp=put('/fictional/capture-plan.json',enc({'input_refs':{anchor['path']:anchor['sha256'],part['path']:part['sha256'],wp:sha(whole)}}))
 cr=put('/fictional/capture-plan-review.json',enc({'owned':True}))
 captured={anchor['path']:anchor['sha256'],part['path']:part['sha256'],wp:sha(whole),cp['path']:cp['sha256'],cr['path']:cr['sha256'],observation['path']:observation['sha256']}
 expected={'schema':'independent_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'checked':True}
 expected_ref=put('/fictional/expected-result.json',enc(expected))
 body="return "+repr(expected)
 if variant=='exception':body="raise RuntimeError('owned exception retaining bytes', raw)"
 if variant=='alias':body="return {'schema':'independent_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'alias':raw}"
 if variant=='result_mismatch':body="return {'schema':'independent_tiny_post_result','proof_acceptance':False,'full_port_complete':False,'checked':False}"
 post=("def validate(capsule,buffers):\n raw=buffers["+repr(wp)+"]\n assert type(raw)is bytes and raw=="+repr(whole)+"\n "+body+"\n").encode()
 post_ref=put('/fictional/post.py',post)
 verifier_ref=put('/fictional/verifier.py',verifier_raw)
 policy={'physical_limits':{'max_files':16384,'max_leaf_bytes':256*2**20,'max_total_bytes':2**31},
  'provider_budget':{'permanent_index_reserve_bytes':16*2**20,'operation_work_reserve_bytes':48*2**20,'max_metadata_result_bytes':131072,'max_retained_metadata_exports':8,'max_accounting_exports':128,'max_accounting_export_owned_bytes':8192},
  'whole_representations':{wp:{'whole':{'path':wp,'sha256':sha(whole),'bytes':len(whole)},'parts':[part]},wp2:{'whole':{'path':wp2,'sha256':sha(whole2),'bytes':len(whole2)},'parts':[part2]}},
  'whole_map_contexts':whole_contexts,
  'fixed_post_replay':{'source':post_ref,'whole_path':wp,'operation_tag':'independent.fixed.post','expected_result_schema':expected['schema'],'expected_result':expected_ref,'expected_result_canonical_sha256':sha(canon(expected)),'capsule_ref':capsule_ref,'capsule_canonical_sha256':sha(canon(capsule)),'logical_captured_map_canonical_sha256':sha(canon(captured)),'logical_captured_map_count':len(captured),'root_observation':observation,'capture_plan':cp,'capture_plan_review':cr,'source_authorities':[authority]},
  'G7':{'archive':ar,'inventory_before':before,'inventory_after':after,'verifier_source':verifier_ref,
   'stream_policy':{'archive_sha256':sha(gz),'archive_bytes':len(gz),'expected_inventory_members':1,'regular_bytes':len(payload),'exact_end_padding':len(tarraw)-2048,'max_uncompressed_bytes':len(tarraw)},
   'selected_logical_obligations':{logical:{'sha256':sha(payload),'bytes':len(payload),'member':member}},'map_contexts':contexts},
  'required_physical_base':dict(pins)}
 owner=ns['_OperationBudget'](pins,buffers,policy)
 provider=ns['make_provider'](owner,verifier_raw)
 return {'owner':owner,'provider':provider,'pins':pins,'buffers':buffers,'policy':policy,'maps':maps,'whole_maps':whole_maps,'logical':logical,'whole_path':wp,'whole2_path':wp2,'whole':whole,'capsule':capsule,'captured':captured,'physical_captured':{p:h for p,h in captured.items()if p!=wp},'anchor':anchor,'data':data,'verifier':verifier_raw}
class Snapshot:
 def __init__(self,f):self.f=f;self.calls=[]
 def file(self,p,h):self.calls.append(('file',p,h));return h
 def read(self,p,h):self.calls.append(('read',p,h));return self.f['buffers'][p]
 def raw(self,r):self.calls.append(('raw',r));return self.f['buffers'][r['path']]
 def doc(self,r):self.calls.append(('doc',r));return json.loads(self.f['buffers'][r['path']])
 def json(self,p,h):self.calls.append(('json',p,h));return json.loads(self.f['buffers'][p])
 def lines(self,p):self.calls.append(('lines',p));return self.f['buffers'][p].decode().splitlines()
class BoundOnly:
 def __init__(self,f):self.f=f;self.calls=[]
 def bind(self,p,h,**kw):self.calls.append(('bind',p,h,kw));return self.f['buffers'][p]if kw.get('retain',True)else None
 def json(self,p,h):self.calls.append(('json',p,h));return json.loads(self.f['buffers'][p])

