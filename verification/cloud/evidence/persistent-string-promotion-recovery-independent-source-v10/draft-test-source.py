"""Bounded source/fictional tests. No physical inputs, archive, processes or gates.

Reader authentication and old recipe authority are explicitly mocked in protocol
fixtures. Separate adapter checks use real SHA256 over fictional bytes. None of
these cases is a full actual preparation or dispatch validation.
"""
import ast,copy,hashlib,json,pathlib,re
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v10'
def require(v,m):
 if not v:raise ValueError(m)
def same(a,b):
 if type(a)is not type(b):return False
 if isinstance(a,dict):return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if isinstance(a,list):return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
scope={'Path':pathlib.PurePosixPath,'ROOT':pathlib.PurePosixPath(str(R)),'CLOUD':pathlib.PurePosixPath(str(C)),
       'require':require,'same_json':same,'re':re,'json':json,'hashlib':hashlib}
exec(compile((H/'source_migration.py').read_bytes(),str(H/'source_migration.py'),'exec'),scope)
cases=[]
def good(name,call):call();cases.append({'name':name,'expected':'pass','passed':True})
def bad(name,call):
 try:call()
 except (ValueError,KeyError,TypeError):cases.append({'name':name,'expected':'refusal','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
F='a'*64
def ref(p):return {'path':str(p),'sha256':F}
class Reader:
 def __init__(self,docs):self.docs=docs;self.files={};self.inputs={}
 def json(self,p,h=None):require(h==F or str(p)==scope['V10_INCIDENT']['path']and h==scope['V10_INCIDENT']['sha256'],'mock descriptor pin');self.files[str(p)]=h;return copy.deepcopy(self.docs[str(p)])
 def file(self,p,h=None):require(type(h)is str and len(h)==64,'mock file pin');self.files[str(p)]=h;self.inputs[str(p)]=(h,None);return h
 def bind(self,p,h,retain=True,gate=False):self.file(p,h);return b'fictional'if retain else None

def fixture():
 manifest_path=scope['V10_MANIFEST'];parent=pathlib.PurePosixPath(manifest_path).parent
 manifest_ref=ref(manifest_path);archive_ref=ref(parent/'whole-failed-generation.tar.gz')
 before_ref=ref(parent/'inventory-before.json');after_ref=ref(parent/'inventory-after.json')
 old=scope['V10_OLD_SHA'];original=scope['V10_OLD_SOURCE'];staged=scope['V10_FAILED_BUILD_SOURCE']
 inv={name:{'path':p,'kind':'file','sha256':old}for name,p in [('generation/AguaLArenaPoolCopy0Loop.v',staged),('controls/'+original.lstrip('/'),original)]}
 manifest={'schema':'persistent_string_promotion_failed_generation_preservation_v4','outer_session':35992,'outer_exit_code':1,'source_before_sha256':old,
  'whole_generation_preserved':True,'originals_unchanged':True,'single_gzip_envelope_crc_size_eof_checked':True,
  'usable_as_origin':False,'kernel_executed':False,'proof_acceptance':False,'full_port_complete':False,'fresh_absence_claimed_by_worker':False,
  'archive':{**archive_ref,'bytes':123},'inventory_before_sha256':F,'inventory_after_sha256':F,'pins':{original:old,staged:old}}
 collection=ref('/fictional/failed-collection.json');review_ref=ref('/fictional/peer.json');record_ref=ref('/fictional/root.json')
 review={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'fictional-independent',
  'whole_generation_manifest':manifest_ref,'failed_collection':collection,'blocking_findings':[],
  'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,
  'checked_files':{v['path']:v['sha256']for v in (manifest_ref,archive_ref,before_ref,after_ref)}}
 record={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','failed_session':35992,'failed_collection':collection,
  'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,
  'whole_generation_manifest':manifest_ref,'independent_review':review_ref}
 job={'session_id':35992,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':113,
  'receipt_refs':[ref('/fictional/receipt-%03d.json'%i)for i in range(113)],'all_command_receipts_listed':True,'preservation':record_ref,'collection':collection}
 incident={'schema':'generation4_independent_fixture_scope_incident_root_disposition_v1','issuer':'root','actual_tool_session':17581,
  'actual_terminal_chunk':'df5bad','actual_terminal_exit_code':1,'actual_tool_return_collected':True,
  'checked_source_and_failure_records':[ref('/fictional/control-%d'%i)for i in range(4)]}
 for k in ('authorized_source_only_scope_respected','subprocess_fork_or_thread_created_by_fixture','production_worker_main_invoked','ordinary_linux_job_receipt_available','pid_or_group_identity_available','fabricated_process_identity','original_source_or_build_mutated_by_reviewed_fixture','temporary_archive_retained','actual_preservation_accepted','proof_acceptance','full_port_complete'):incident[k]=False
 docs={manifest_path:manifest,before_ref['path']:inv,after_ref['path']:copy.deepcopy(inv),record_ref['path']:record,review_ref['path']:review,scope['V10_INCIDENT']['path']:incident}
 return {'docs':docs,'history':{'jobs':[job]},'job':job,'manifest':manifest,'review':review,'record':record,'incident':incident,'before':inv,'after':docs[after_ref['path']]}
def run(f):return scope['v10_provenance'](Reader(f['docs']),f['history'])
good('fictional complete provenance',lambda:run(fixture()))
mutations=[('missing failed job',lambda f:f['history']['jobs'].clear()),('duplicate failed job',lambda f:f['history']['jobs'].append(copy.deepcopy(f['job']))),
 ('wrong failed role',lambda f:f['job'].__setitem__('role','whole_failed_generation_preservation')),('bool exit',lambda f:f['job'].__setitem__('exit_code',True)),
 ('incomplete receipt count',lambda f:f['job'].__setitem__('actual_command_count',112)),('missing receipt',lambda f:f['job']['receipt_refs'].pop()),
 ('missing preservation',lambda f:f['job'].__setitem__('preservation',None)),('wrong old digest',lambda f:f['manifest'].__setitem__('source_before_sha256',scope['V10_NEW_SHA'])),
 ('wrong archive path',lambda f:f['manifest']['archive'].__setitem__('path','/fictional/substitute.tar.gz')),('missing archive peer pin',lambda f:f['review']['checked_files'].pop(f['manifest']['archive']['path'])),
 ('missing inventory peer pin',lambda f:f['review']['checked_files'].pop(str(pathlib.PurePosixPath(scope['V10_MANIFEST']).parent/'inventory-before.json'))),
 ('peer root identity',lambda f:f['review'].__setitem__('reviewer','root')),('peer blocker',lambda f:f['review'].__setitem__('blocking_findings',['blocked'])),
 ('archive unavailable',lambda f:f['manifest'].__setitem__('whole_generation_preserved',False)),('claimed origin',lambda f:f['record'].__setitem__('usable_as_origin',True)),
 ('wrong canonical inventory label',lambda f:f['before']['controls/'+scope['V10_OLD_SOURCE'].lstrip('/')].__setitem__('path','/fictional/other.v')),
 ('missing staged source',lambda f:f['before'].pop('generation/AguaLArenaPoolCopy0Loop.v')),
 ('invented fixture command',lambda f:f['history']['jobs'].append({'session_id':17581})),('fixture accepted',lambda f:f['incident'].__setitem__('actual_preservation_accepted',True)),
 ('fixture fabricated PID',lambda f:f['incident'].__setitem__('fabricated_process_identity',True)),('missing fixture control',lambda f:f['incident']['checked_source_and_failure_records'].pop())]
for name,mutate in mutations:
 f=fixture();mutate(f);bad(name,lambda f=f:run(f))

# Authenticating adapter test over fictional bytes, with explicit fixture-only
# SHA constants. Real source module globals used by production are not modified.
adapter_scope=dict(scope);adapter_scope['V10_OLD_SHA']=hashlib.sha256(b'old fictional bytes').hexdigest()
cls=next(n for n in ast.parse((H/'source_migration.py').read_text()).body if isinstance(n,ast.ClassDef)and n.name=='V10HistoricalSourceView')
exec(compile(ast.Module(body=[cls],type_ignores=[]),'<fictional adapter>', 'exec'),adapter_scope)
class ByteReader:
 def __init__(self):
  self.buffers={scope['V10_BEFORE_SOURCE']:b'old fictional bytes','/fictional/second.v':b'second'};self.files={}
  self.buffers[str(pathlib.PurePosixPath(scope['V10_MANIFEST']).parent/'whole-failed-generation.tar.gz')]=b'fictional archive'
 def file(self,p,h=None):require(p in self.buffers and hashlib.sha256(self.buffers[p]).hexdigest()==h,'fictional byte authentication');self.files[p]=h;return h
 def bind(self,p,h,retain=True,gate=False):self.file(p,h);return self.buffers[p]if retain else None
 def json(self,p,h=None):self.file(p,h);return json.loads(self.buffers[p])
def adapter():
 b=ByteReader();p={'schema':'persistent_string_promotion_v10_historical_source_provenance_v1','manifest':ref(scope['V10_MANIFEST']),
  'archive':{'path':str(pathlib.PurePosixPath(scope['V10_MANIFEST']).parent/'whole-failed-generation.tar.gz'),'sha256':hashlib.sha256(b'fictional archive').hexdigest()},
  'before_source':{'path':scope['V10_BEFORE_SOURCE'],'sha256':adapter_scope['V10_OLD_SHA']}}
 return b,p
def viewcase(mode):
 b,p=adapter();v=adapter_scope['V10HistoricalSourceView'](b,mode,p);v.file(scope['V10_OLD_SOURCE'],adapter_scope['V10_OLD_SHA'])
 require(scope['V10_OLD_SOURCE']not in b.files and b.files[scope['V10_BEFORE_SOURCE']]==adapter_scope['V10_OLD_SHA'],'historical observation path preserved')
 v.file('/fictional/second.v',hashlib.sha256(b'second').hexdigest());return b,p,v
for mode in ('snapshot','bound'):good('authenticating '+mode+' retained path only',lambda mode=mode:viewcase(mode))
b,p,v=viewcase('snapshot')
bad('old path with new digest',lambda:v.file(scope['V10_OLD_SOURCE'],scope['V10_NEW_SHA']))
bad('old path without digest',lambda:v.file(scope['V10_OLD_SOURCE']))
bad('retained wrong digest',lambda:v.file(scope['V10_BEFORE_SOURCE'],scope['V10_NEW_SHA']))
bad('arbitrary second redirect not supported',lambda:v.file('/fictional/not-the-loop.v',adapter_scope['V10_OLD_SHA']))
bad('historical path lexical parent alias',lambda:v.file(str(pathlib.PurePosixPath(scope['V10_OLD_SOURCE']).parent/'../rocq/AguaLArenaPoolCopy0Loop.v'),adapter_scope['V10_OLD_SHA']))
q=copy.deepcopy(p);q['before_source']['path']='/fictional/other-before.v'
bad('wrong retained provenance path',lambda:adapter_scope['V10HistoricalSourceView'](ByteReader(),'snapshot',q))
q=copy.deepcopy(p);q.pop('archive');bad('missing archive provenance',lambda:adapter_scope['V10HistoricalSourceView'](ByteReader(),'snapshot',q))
q=copy.deepcopy(p);q['second_redirect']={};bad('additional redirect field refused',lambda:adapter_scope['V10HistoricalSourceView'](ByteReader(),'snapshot',q))

# Current recipe contracts use only fixed source metadata; physical reads and
# the full prior authority predicate are mocked and recorded, never inferred.
def read_source(p):return json.loads(pathlib.Path(p).read_bytes())
recovery=read_source(C/'persistent-string-promotion-launcher-candidate-v10.json')
historical=read_source(C/'persistent-string-promotion-launcher-candidate-v6.json')
recipe=read_source(recovery['current_recipe']['path']);old=read_source(historical['recipe']['path'])
paths=[recipe[k]['path']for k in ('concrete_recipe','expected_request','source_delta','plan','pins','reuse_derivation')]
docs={p:read_source(p)for p in paths};docs[recovery['current_recipe']['path']]=recipe
delta=docs[recipe['source_delta']['path']]
for k in ('old_plan','old_pins'):docs[delta[k]['path']]=read_source(delta[k]['path'])
class SourceReader(Reader):
 def json(self,p,h=None):self.files[str(p)]=h;return copy.deepcopy(self.docs[str(p)])
provenance=run(fixture());old_calls=[]
def old_spy(view,base):
 require(isinstance(view,scope['V10HistoricalSourceView']) and base is historical,'entire prior recipe routed through exact historical view')
 view.file(scope['V10_OLD_SOURCE'],scope['V10_OLD_SHA']);old_calls.append(True);return copy.deepcopy(old)
scope['verify_recipe']=old_spy
def current(ds=None,rec=None):
 reader=SourceReader(copy.deepcopy(docs if ds is None else ds));value=scope['v10_verify_current_recipe'](reader,recovery if rec is None else rec,historical,provenance)
 require(reader.files[scope['V10_OLD_SOURCE']]==scope['V10_NEW_SHA'] and reader.files[scope['V10_BEFORE_SOURCE']]==scope['V10_OLD_SHA'],'separate historical/current observations')
 require(all(reader.files.get(str(R/row['path']))==row['sha256']for row in (docs if ds is None else ds)[recipe['plan']['path']]['modules'].values()),'all694 current source observations')
 require(value[0]['predecessors']is historical['predecessors'],'historical predecessor identity retained')
 return value
good('full current source delta with mocked old authority',current)
def change_doc(name,path,mutate):
 d=copy.deepcopy(docs);mutate(d[path]);bad(name,lambda:current(d))
rp=recovery['current_recipe']['path'];cp=recipe['concrete_recipe']['path'];np=recipe['plan']['path'];pp=recipe['pins']['path'];rq=recipe['expected_request']['path'];ru=recipe['reuse_derivation']['path']
change_doc('wrong V5 argv',rp,lambda o:o['command_argv'].__setitem__(-1,'8'))
change_doc('V5 recipe active',rp,lambda o:o.__setitem__('ready',True))
change_doc('filled actual anchor',rp,lambda o:o['actual_anchors'].__setitem__('fresh_one_shot_gate',{}))
change_doc('V5 build reuse',rp,lambda o:o['destinations'].__setitem__('build','/workspace/.proof-native/linux-persistent-string-promotion-v4'))
change_doc('resource weakening',rp,lambda o:o['resource_contract']['fixed_arguments'].__setitem__('reserve_gib',0))
change_doc('second changed module',np,lambda o:o['modules']['X64Words'].__setitem__('sha256','b'*64))
change_doc('changed imports',np,lambda o:o['modules']['AguaLArenaPoolCopy0Loop']['imports'].pop())
change_doc('wrong new loop digest',pp,lambda o:o.__setitem__('AguaLArenaPoolCopy0Loop',scope['V10_OLD_SHA']))
change_doc('request integer instead of float',rq,lambda o:o.__setitem__('compile_seconds',300))
change_doc('concrete compiler authority',cp,lambda o:o.__setitem__('compiler_launch_authorized',True))
change_doc('reuse original false count',ru,lambda o:o.__setitem__('reuse_count',576))
change_doc('reuse fake artifact acceptance',ru,lambda o:o.__setitem__('current_original_artifact_bytes_rehashed',True))
change_doc('duplicate fresh partition',ru,lambda o:o['fresh_compile_in_order'].__setitem__(0,o['fresh_compile_in_order'][1]))

# Conservation and source routing checks; these do not run operational methods.
cons=json.loads((H/'conservation.json').read_text())
good('outer only two old functions changed',lambda:require(cons['outer']['changed']==['preflight_v7','main_v7'],'outer delta'))
good('guard only two old functions changed',lambda:require(cons['guard']['changed']==['v7_source_authority','main_v7'],'guard delta'))
good('materializer only three old functions changed',lambda:require(cons['materializer']['changed']==['retained_pure_functions','source_closure','prepare'],'materializer delta'))
outer=(E/'launch-persistent-string-promotion-actual-v10.py').read_text();guard=(E/'run-persistent-string-promotion-guard-v10.py').read_text();material=(E/'persistent-string-promotion-boundary-builder-source-v5/materialize_boundary.draft.py').read_text()
for label,s in [('outer',outer),('guard',guard),('materializer',material)]:good(label+' complete syntax',lambda s=s:ast.parse(s))
def funcs(s):return {n.name:ast.dump(n,include_attributes=False)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
for label,oldfile,new in [('outer',E/'launch-persistent-string-promotion-actual-v9.py',outer),('guard',E/'run-persistent-string-promotion-guard-v9.py',guard),('materializer',E/'persistent-string-promotion-boundary-builder-source-v4/materialize_boundary.py',material)]:
 a,b=funcs(oldfile.read_text()),funcs(new)
 for name in cons[label]['unchanged']:good(label+' unchanged '+name,lambda name=name,a=a,b=b:require(a[name]==b[name],'AST preservation'))
require(old_calls,'mocked old authority was invoked')
result={'schema':'persistent_string_promotion_v10_source_fixture_results_v1','scope':'Source/fictional protocol and adapter tests only; no actual full preparation, physical/archive capture, process scan, gate or proof job.',
 'authentication_mocked_in_protocol_cases':True,'old_recipe_predicate_mocked_only_in_routing_cases':True,'cases':cases,'passed':len(cases),
 'positive':sum(c['expected']=='pass'for c in cases),'refusal':sum(c['expected']=='refusal'for c in cases),'proof_acceptance':False,'full_port_complete':False}
with (H/'source-test-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('cases','scope')},sort_keys=True))
