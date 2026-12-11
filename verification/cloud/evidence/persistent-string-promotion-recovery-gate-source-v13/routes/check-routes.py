"""Source/retained-JSON fixtures; every native payload request is fictional."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v13/routes'
checks=[];checked={};requests=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def read(path,sha=None):
 p=Path(path);assert p.is_relative_to(C)and p.suffix in('.json','.py','.txt')and not p.is_symlink()and p.stat().st_size<=16*2**20
 raw=p.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert sha is None or sha==digest
 checked[str(p)]=digest;return raw
def reject(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(name);return
 raise ValueError('accepted negative fixture '+name)
def main():
 assert len(sys.argv)==3
 source=read(sys.argv[1]);ns={'__name__':'_source_fixture'};exec(compile(source,'<source-fixture>','exec'),ns)
 if ns['V13_HELPER_STATUS']=='HELD_PENDING_SOURCE':
  reject('pending activation rejected',ns['v13_history_require_activation'])
  # Owned fictional descriptors close activation only; not used as actual records.
  ns['V13_HELPER_STATUS']='SOURCE_CANDIDATE'
  for k,v in ns['V13_HISTORY_STATIC_BINDINGS'].items():
   if v is None:ns['V13_HISTORY_STATIC_BINDINGS'][k]={'path':str(H/('fictional-'+k+'.json')),'sha256':'1'*64}
 ns['v13_history_require_activation']();check('closed activation descriptor shapes',True)
 stat=read(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f')
 names={'require','integer','parse_proc_stat','validate_leader'};nodes=[n for n in ast.parse(stat).body if isinstance(n,ast.FunctionDef)and n.name in names]
 check('four original pure identity helpers selected',len(nodes)==4);identity={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<identity-fixture>','exec'),identity)
 a=ns['V13_G7_ANCHORS']; failed_metadata=json.loads(read(ns['V13_FAILED_RECEIPT_METADATA']['path'],ns['V13_FAILED_RECEIPT_METADATA']['sha256']))
 redirects={row['receipt']['path']:row['retained_receipt']['path']for row in failed_metadata['rows']}
 redirects[a['receipt']['path']]=str(E/'persistent-string-promotion-generation7-preservation-actual-v1/retained-attempt/receipt.json')
 class Memory:
  def __init__(self):self.overrides={};self.omit=set()
  def doc(self,ref):
   if ref['path']in self.omit:raise ValueError('omitted owned fixture')
   if ref['path']in self.overrides:return copy.deepcopy(self.overrides[ref['path']])
   return json.loads(read(redirects.get(ref['path'],ref['path']),ref['sha256']))
  def raw(self,ref):
   ns['ref'](ref);requests.append(ref)
   if ref['path']in self.omit:raise ValueError('omitted owned raw fixture')
   if ref==ns['fixed']('post')or ref==a['loader']:return read(ref['path'],ref['sha256'])
   return b'FICTIONAL_PAYLOAD_NO_CAPTURE_OR_INPUT_INTEGRITY_AUTHORITY'
 mem=Memory()
 legacy={**identity,'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6',
  'v10_provenance':lambda *x:{'before_source':{'path':str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v'),'sha256':'5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'}},
  'v12_prior_pool_provenance':lambda *x:{'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}},
  'v12_pool_provenance':lambda *x:{'before_source':{'path':ns['V12_POOL_CHECKED_BEFORE'],'sha256':ns['V12_POOL_CHECKED_OLD']}},
  'v13_preparation_provenance':lambda *x:{'before_source':{'path':ns['V13_PREPARATION_CHECKED_BEFORE'],'sha256':ns['V13_PREPARATION_CHECKED_OLD']},'manifest':a['manifest'],'archive':a['archive']}}
 history=mem.doc(ns['V13_FAILED_CONTROL_HISTORY']);job=copy.deepcopy(history['jobs'][-1])
 check('retained118 metadata/control/raw closure passes',ns['v13_failed_job_controls'](mem,job,legacy)==[166343,166345,166346,166347,166363])
 failed=mem.doc(ns['V13_FAILED_RECEIPT'])
 check('exact primitive compiler+1 accepted',ns['v13_receipt_exit'](mem,job,ns['V13_FAILED_RECEIPT'],failed)==1)
 for code in (True,False,-15,2,1.0,'1',None):
  value=copy.deepcopy(failed);value['exit_code']=code
  reject('failed receipt rejects '+repr(code),lambda v=value:ns['v13_receipt_exit'](mem,job,ns['V13_FAILED_RECEIPT'],v))
 value=copy.deepcopy(failed);value['stop_action']=None
 reject('failed receipt rejects invented stop action',lambda:ns['v13_receipt_exit'](mem,job,ns['V13_FAILED_RECEIPT'],value))
 for key in ('control_pids','receipt_refs'):
  bad=copy.deepcopy(job);bad[key]=bad[key][:-1]
  reject('failed closure omitted '+key,lambda b=bad:ns['v13_failed_job_controls'](mem,b,legacy))
 for field in ('declared_input_refs','declared_raw_evidence_refs'):
  bad=copy.deepcopy(failed_metadata);bad[field].pop(next(iter(bad[field])))
  mem.overrides[ns['V13_FAILED_RECEIPT_METADATA']['path']]=bad
  reject('failed closure omitted '+field,lambda:ns['v13_failed_job_controls'](mem,job,legacy));mem.overrides.clear()
 archive={'session_id':87576,'role':'whole_failed_generation_preservation',
  'collection':a['collection'],'outcome':a['outcome'],'launch_start':a['launch_start'],
  'collection_schema':ns['V13_G7_COLLECTION_SCHEMA'],'outcome_schema':ns['V13_G7_OUTCOME_SCHEMA'],
  'exit_code':0,'receipt_refs':[a['receipt']],'actual_command_count':1,'all_command_receipts_listed':True,
  'control_pids':[170834,170836,170837,170838],'preservation':None}
 collection,outcome=ns['v13_generation7_collected_pair'](mem,archive,legacy,history)
 check('full G7 retained JSON route with fictional raw reader',outcome['receipt_sha256']==a['receipt']['sha256'])
 check('all raw archive evidence descriptors requested',all({'path':ns['V13_G7_ATTEMPT']+'/'+k,'sha256':v}in requests for k,v in ns['V13_G7_RAW_EVIDENCE'].items()))
 validator=ns['v13_generation7_collection_validator'](mem.raw(ns['fixed']('post')),ns['V13_G7_COLLECTION_SCHEMA'],0)
 argv=ns['v13_generation7_template_argv'](mem,legacy,history)
 for name,edit in [
  ('minimal shell quoting',lambda c:c['start']['arguments'].__setitem__('cmd',__import__('shlex').join(argv))),
  ('wrong session',lambda c:c.__setitem__('session_id',87577)),
  ('bool terminal exit',lambda c:(c['tool_result'].__setitem__('exit_code',False),c['collections'][-1]['tool_result'].__setitem__('exit_code',False))),
  ('missing poll timestamp',lambda c:c['collections'][0].pop('recorded_utc')),
  ('wrong stdout',lambda c:c['collections'][-1]['tool_result'].__setitem__('output','{}\n'))]:
  bad=copy.deepcopy(collection);edit(bad);reject('G7 full11 rejects '+name,lambda b=bad:validator(b,argv,outcome))
 bad=copy.deepcopy(collection);bad['collections'].pop(0);mem.overrides[a['collection']['path']]=bad
 reject('closed87576 route rejects missing intermediate poll',lambda:ns['v13_generation7_collected_pair'](mem,archive,legacy,history));mem.overrides.clear()
 for key in ('session_id','control_pids','receipt_refs'):
  bad=copy.deepcopy(archive);bad[key]=False if key=='session_id'else bad[key][:-1]
  reject('G7 route rejects '+key,lambda b=bad:ns['v13_generation7_collected_pair'](mem,b,legacy,history))
 for k in ('collection','outcome','launch_start'):
  bad=copy.deepcopy(archive);bad[k]['sha256']='0'*64
  reject('G7 exact descriptor rejects '+k,lambda b=bad:ns['v13_generation7_collected_pair'](mem,b,legacy,history))
 for rawname in ns['V13_G7_RAW_EVIDENCE']:
  mem.omit={ns['V13_G7_ATTEMPT']+'/'+rawname}
  reject('G7 missing raw '+rawname,lambda:ns['v13_generation7_collected_pair'](mem,archive,legacy,history));mem.omit.clear()
 before=len(requests);ns['v10_historical_checked_map'](mem,{ns['V13_PREPARATION_CHECKED_SOURCE']:ns['V13_PREPARATION_CHECKED_OLD']},legacy,history)
 check('Preparation mapping alone selects retained before source',requests[before:]==[{'path':ns['V13_PREPARATION_CHECKED_BEFORE'],'sha256':ns['V13_PREPARATION_CHECKED_OLD']}])
 wrong=dict(legacy);wrong['v13_preparation_provenance']=lambda *x:{'before_source':{'path':ns['V13_PREPARATION_CHECKED_SOURCE'],'sha256':ns['V13_PREPARATION_CHECKED_OLD']}}
 reject('historical mapping rejects canonical oldsource alias',lambda:ns['v10_historical_checked_map'](mem,{ns['V13_PREPARATION_CHECKED_SOURCE']:ns['V13_PREPARATION_CHECKED_OLD']},wrong,history))
 for key,newvalue in [('schema','promotion_generation6_preservation_root_actual_review_v1'),('actual_tool_session',20696),('archive_member_count',13391),('full_actual_dispatch_start_all_polls_terminal_verified',False)]:
  bad=mem.doc(a['root_actual']);bad[key]=newvalue;mem.overrides[a['root_actual']['path']]=bad
  reject('G7 root replay/mismatch '+key,lambda:ns['v13_generation7_collected_pair'](mem,archive,legacy,history));mem.overrides.clear()
 bad=mem.doc(a['receipt']);bad['evidence_files']['samples.jsonl']='0'*64;mem.overrides[a['receipt']['path']]=bad
 reject('G7 raw declared digest mismatch',lambda:ns['v13_generation7_collected_pair'](mem,archive,legacy,history));mem.overrides.clear()
 bad=mem.doc(a['root_actual']);bad['checked_files'].pop(ns['V13_G7_ATTEMPT']+'/samples.jsonl');mem.overrides[a['root_actual']['path']]=bad
 reject('G7 root checked raw omission',lambda:ns['v13_generation7_collected_pair'](mem,archive,legacy,history));mem.overrides.clear()
 bad=copy.deepcopy(failed_metadata);path=next(iter(bad['declared_raw_evidence_refs']));bad['declared_raw_evidence_refs'][path]='0'*64
 mem.overrides[ns['V13_FAILED_RECEIPT_METADATA']['path']]=bad
 reject('failed declared raw digest mismatch',lambda:ns['v13_failed_job_controls'](mem,job,legacy));mem.overrides.clear()
 prior=mem.doc(ns['V13_PREFIX_HISTORY']);vectors=mem.doc(ns['V13_PREFIX_VECTORS']);context={'leaders':vectors['leaders'][:234]}
 ns['v13_history_scope'](mem,prior,context);check('exact retained13 prefix704/68/470 and original11 preserved',True)
 for name,edit in [('omitted archive',lambda x:x['jobs'].pop()),('replayed session',lambda x:x['jobs'][-1].__setitem__('session_id',20696)),('invented null session',lambda x:x['jobs'][3].__setitem__('session_id',1)),('missing control',lambda x:x['all_known_control_pids'].pop())]:
  bad=copy.deepcopy(prior);edit(bad);reject('prefix rejects '+name,lambda b=bad:ns['v13_history_scope'](mem,b,context))
 for key in ('complete_for_future_admission','root_history_issued'):
  bad=mem.doc(ns['V13_PREFIX_STATUS']);bad[key]=True;mem.overrides[ns['V13_PREFIX_STATUS']['path']]=bad
  reject('prefix status rejects authority upgrade '+key,lambda:ns['v13_history_scope'](mem,prior,context));mem.overrides.clear()
 baseline=read(E/'persistent-string-promotion-recovery-gate-source-v12/recovery_operational_v12.py','552cabb66ce15b6aae177f29bbdc076f5f1829b63d66a2de5614320be85c9fd8').decode()
 def defs(s):return {n.name:ast.get_source_segment(s,n)for n in ast.parse(s).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 old=defs(baseline);new=defs(source.decode())
 check('exact three existing definition changes',{k for k,v in old.items()if new.get(k)!=v}=={'v10_historical_checked_map','later_history','validate'})
 check('all inherited globals byte-identical',all(ast.get_source_segment(baseline,n)==ast.get_source_segment(source.decode(),ast.parse(source).body[i])for i,n in enumerate(ast.parse(baseline).body)if isinstance(n,(ast.Assign,ast.AnnAssign))))
 check('exact Inputs class16384/256MiB/2GiB',hashlib.sha256(new['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
 check('original negative-exit functions unchanged',all(old[k]==new[k]for k in ('v11_receipt_exit','v12_receipt_exit','v12_failed_70628_exit')))
 required={v['path']:v['sha256']for v in requests}
 report={'schema':'promotion_v13_retained_metadata_source_fixture_v1','candidate':{'path':sys.argv[1],'sha256':hashlib.sha256(source).hexdigest()},'checks_passed':len(checks),'checks':checks,'checked_source_and_retained_json':checked,'fictional_raw_request_count':len(requests),'fictional_raw_request_refs':required,'inherited_definition_count':len(old),'unchanged_inherited_definition_count':len(old)-3,'new_definition_count':len(new)-len(old),'fixture_scope':'New G7 failed/archive functions, strict collection adapter, full source-prefix scope, and complete source conservation. Historical provenance callbacks are isolated fictional selectors. No full later_history replay or physical payload integrity established.','payload_bytes_read_or_hashed':False,'actual_runtime_admission_performed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();dest=Path(sys.argv[2]);assert dest.is_relative_to(H)
 with dest.open('xb')as f:f.write(raw)
 print(json.dumps({'checks':len(checks),'metadata_source_files':len(checked),'fictional_requests':len(requests),'report_sha256':hashlib.sha256(raw).hexdigest(),'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
