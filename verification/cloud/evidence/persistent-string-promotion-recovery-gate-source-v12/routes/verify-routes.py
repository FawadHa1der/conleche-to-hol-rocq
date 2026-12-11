"""Finite source and fictional memory checks. No real runtime closure is executed."""
import ast,copy,hashlib,json,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12/routes'
checks=[]
def check(name,value):
 if not value:raise ValueError(name)
 checks.append(name)
def bad(name,call):
 try:call()
 except (ValueError,RuntimeError,KeyError,TypeError,AssertionError):checks.append('refused '+name)
 else:raise ValueError('accepted '+name)
def main():
 old=(E/'persistent-string-promotion-recovery-gate-source-v11/recovery_operational_v11.py').read_text();new=(H/'recovery_operational_v12.draft.py').read_text()
 a=ast.parse(old);b=ast.parse(new)
 before={n.name:ast.get_source_segment(old,n)for n in a.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 after={n.name:ast.get_source_segment(new,n)for n in b.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 for name,text in before.items():
  if name not in ('Inputs','v10_historical_checked_map','later_history','validate'):check('unchanged definition '+name,after[name]==text)
 check('only count comparator changed in Inputs',after['Inputs']==before['Inputs'].replace('0<len(pins)<=8192','0<len(pins)<=16384'))
 check('independent exact class source pin',hashlib.sha256(after['Inputs'].encode()).hexdigest()=='33c911be02b81f3fddd44e2e378bdeb5d30ad7778895519ce99a401b48804f23')
 for n in a.body:
  if isinstance(n,ast.Assign):
   matches=[m for m in b.body if isinstance(m,ast.Assign)and ast.dump(ast.Tuple(elts=m.targets),include_attributes=False)==ast.dump(ast.Tuple(elts=n.targets),include_attributes=False)]
   check('unchanged assignment '+ast.unparse(n.targets[0]),len(matches)==1 and ast.dump(n,include_attributes=False)==ast.dump(matches[0],include_attributes=False))
 check('module has no executable entrypoint',all(isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)for n in b.body))
 ns={'__name__':'_fictional_v12_source_checks'};exec(compile(b,'<inert-source-functions>','exec'),ns)
 for count in (0,1,8192,8193,12274,16384,16385):
  pins={str(R/'fictional-count'/str(i)):'0'*64 for i in range(count)}
  if 1<=count<=16384:ns['Inputs'](None,None,pins,None);checks.append('fictional count accepted '+str(count))
  else:bad('fictional count '+str(count),lambda:ns['Inputs'](None,None,pins,None))
 ns['v12_history_require_activation']();checks.append('static bindings all concrete')
 post=(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py').read_bytes()
 def collection(schema,sid,exit_code,output):
  argv=['fictional-program','fixture'];start={'tool':'exec_command','arguments':{'cmd':shlex.join(argv),'workdir':str(R),'max_output_tokens':1000,'yield_time_ms':1000},'tool_result':{'chunk_id':'fictional-start','wall_time_seconds':0.1,'original_token_count':0,'output':'','session_id':sid}}
  poll={'tool':'write_stdin','arguments':{'session_id':sid,'chars':'','max_output_tokens':1000,'yield_time_ms':1000},'tool_result':{'chunk_id':'fictional-terminal','wall_time_seconds':0.1,'original_token_count':1,'output':output,'exit_code':exit_code},'recorded_utc':'2026-01-01T00:00:01+00:00'}
  return {'schema':schema,'recorded_utc':'2026-01-01T00:00:02+00:00','session_id':sid,'start':start,'collections':[poll],**{k:poll[k]for k in ('tool','arguments','tool_result')},'direct_tool_terminal_collected':True,'proof_acceptance':False,'full_port_complete':False},argv
 for sid in (42707,46293):
  spec=ns['V12_DIRECT_SPECS'][sid];out={'attempt':'/fictional/attempt','status':'resource_stopped'if sid==42707 else'command_passed_not_proof_accepted','failure':'RuntimeError: wall time cap'if sid==42707 else None}
  record,argv=collection(spec['job']['collection_schema'],sid,spec['job']['exit_code'],json.dumps(out,allow_nan=False)+'\n');validate=ns['v12_direct_collection_validator'](post,sid)
  validate(record,argv,out);checks.append('fictional direct full11 accepted '+str(sid))
  for label,mutate in [('missing poll UTC',lambda d:d['collections'][0].pop('recorded_utc')),('invented start UTC',lambda d:d['start'].__setitem__('recorded_utc','2026-01-01T00:00:00+00:00')),('raw signal as tool exit',lambda d:d['collections'][0]['tool_result'].__setitem__('exit_code',-15)),('wrong schema',lambda d:d.__setitem__('schema','generic_diagnostic')),('missing terminal',lambda d:d['collections'].clear()),('invented outer',lambda d:d['collections'][0]['tool_result'].__setitem__('output',json.dumps({'outer_exit_code':0})+'\n'))]:
   changed=copy.deepcopy(record);mutate(changed);bad(label+' '+str(sid),lambda:validate(changed,argv,out))
 bad('generic direct session',lambda:ns['v12_direct_collection_validator'](post,999))
 out={'status':'command_passed_not_proof_accepted','proof_acceptance':False,'full_port_complete':False}
 record,argv=collection(ns['V12_G6_COLLECTION_SCHEMA'],20696,0,json.dumps(out,sort_keys=True)+'\n');validate=ns['v12_generation6_collection_validator'](post,ns['V12_G6_COLLECTION_SCHEMA'],0)
 validate(record,argv,out);checks.append('fictional G6 timed full11 accepted')
 changed=copy.deepcopy(record);changed['collections'][0].pop('recorded_utc');bad('G6 untimed exception',lambda:validate(changed,argv,out))
 class Mem:
  def __init__(self,docs):self.docs=docs;self.reads=[]
  def doc(self,r):self.reads.append(r);return self.docs[r['path']]
  def raw(self,r):self.reads.append(r);return b'fictional-no-payload'
 fref=ns['V12_FAILED_RECEIPT'];anchors=ns['V12_FAILED_JOB_ANCHORS'];prefix='/workspace/.proof-native/linux-persistent-string-promotion-v6/evidence/'
 refs=[fref]+[{'path':prefix+'fictional-'+str(i)+'/receipt.json','sha256':'0'*64}for i in range(114)]
 job={'session_id':70628,'role':'ordinary_proof_or_audit','exit_code':1,'actual_command_count':115,'all_command_receipts_listed':True,'receipt_refs':refs,**anchors};stop=[{'pid':132797,'signal':15,'start_ticks':4915789}]
 metadata={'schema':'persistent_string_promotion_v6_failure_root_metadata_disposition_v1','issuer':'root','actual_tool_session':70628,'actual_tool_terminal_collected':True,'actual_tool_terminal_exit_code':1,'exact_reviewed_guard_dispatch_and_all_actual_returns_verified':True,'command_receipt_count':115,'failure_receipt':fref,'checked_files':{r['path']:r['sha256']for r in [*refs,*anchors.values()]},'failure':'RuntimeError: wall time cap','failure_kind':'supervised_compile_wall_time_cap_no_diagnostic_tactic_location','failed_module':'AguaLArenaPoolCopy0','outer_status':'producer_failed','stop_action':stop,**{k:False for k in ('whole_failed_generation_archived','complete_control_union_accepted','fresh_current_absence_observed','kernel_audit_performed','failed_generation_reusable_or_accepted','proof_acceptance','full_port_complete')}}
 receipt={'exit_code':-15,'status':'resource_stopped','failure':'RuntimeError: wall time cap','stop_action':stop,'leader':{'pid':132797,'pgrp':132797,'ppid':132233,'start_ticks':4915789},'command':['/workspace/.proof-native/opam/conleche-linux/bin/coqc','-q','-R','.','ConLeche','AguaLArenaPoolCopy0.v'],'cwd':'/workspace/.proof-native/linux-persistent-string-promotion-v6','policy':{'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap','reserve_bytes':7*2**30,'rss_cap_bytes':4*2**30,'sampling_seconds':0.1,'timeout_seconds':300,'warning':'sampling is not an allocation reservation or hard cgroup limit'},'scope':'command execution evidence only','proof_acceptance':False,'full_port_complete':False,'elapsed_seconds':300.14434465199884}
 mem=Mem({ns['V12_FAILURE_METADATA']['path']:metadata});check('fictional70628 exact negative exit',ns['v12_receipt_exit'](mem,job,fref,receipt)==-15)
 for label,key,value in [('other negative','exit_code',-9),('changed parent','leader',{**receipt['leader'],'ppid':9}),('rounded timeout','elapsed_seconds',300.144),('changed cap','policy',{**receipt['policy'],'timeout_seconds':600})]:
  changed=copy.deepcopy(receipt);changed[key]=value;bad(label,lambda:ns['v12_receipt_exit'](mem,job,fref,changed))
 bad('wrong stopped descriptor',lambda:ns['v12_receipt_exit'](mem,job,{**fref,'sha256':'0'*64},receipt))
 bad('wrong stopped session',lambda:ns['v12_failed_70628_exit'](mem,{**job,'session_id':73700},fref,receipt))
 mem=Mem({});seen=[]
 legacy={'v12_pool_provenance':lambda i,h:seen.append('new5167')or{'before_source':{'path':ns['V12_POOL_CHECKED_BEFORE'],'sha256':ns['V12_POOL_CHECKED_OLD']}},'v12_prior_pool_provenance':lambda i,h:seen.append('old31b')or{'before_source':{'path':ns['V11_POOL_CHECKED_BEFORE'],'sha256':ns['V11_POOL_CHECKED_OLD']}}}
 for sha,path in [(ns['V12_POOL_CHECKED_OLD'],ns['V12_POOL_CHECKED_BEFORE']),(ns['V11_POOL_CHECKED_OLD'],ns['V11_POOL_CHECKED_BEFORE']),('809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617',ns['V12_POOL_CHECKED_SOURCE'])]:
  ns['v10_historical_checked_map'](mem,{ns['V12_POOL_CHECKED_SOURCE']:sha},legacy,{});check('exact historical selector '+sha[:8],mem.reads[-1]['path']==path)
 check('old/new provenance not recursive',seen==['new5167','old31b'])
 docs={r['path']:json.loads(Path(r['path']).read_text())for r in [ns['V12_PREFIX_HISTORY'],ns['V12_PREFIX_VECTORS'],ns['V12_PREFIX_STATUS'],ns['V12_PRIOR_SEVEN_HISTORY']]}
 prefixdoc=docs[ns['V12_PREFIX_HISTORY']['path']];vectors=docs[ns['V12_PREFIX_VECTORS']['path']];context={'leaders':vectors['leaders'][:234],'disposition':prefixdoc['root_disposition']}
 runtime={**prefixdoc,'issuer':'root','schema':'persistent_string_promotion_post_disposition_history_v12','all_jobs_since_disposition_listed':True}
 ns['v12_history_scope'](Mem(docs),runtime,context);checks.append('metadata fixture exact eleven rows585/59')
 for label,mutate in [('omit genuine null job',lambda h:h['jobs'].pop(3)),('invent ordinary diagnostic outer',lambda h:h['jobs'][10].__setitem__('role','ordinary_proof_or_audit')),('omit control',lambda h:h['all_known_control_pids'].pop()),('append future job',lambda h:h['jobs'].append(copy.deepcopy(h['jobs'][-1])))]:
  changed=copy.deepcopy(runtime);mutate(changed);bad(label,lambda:ns['v12_history_scope'](Mem(docs),changed,context))
 bad('source prefix authority',lambda:ns['later_history'](Mem(docs),ns['V12_PREFIX_HISTORY'],context,{'v12_prior_pool_provenance':lambda *a:None},json.loads))
 incomplete={**runtime,'all_jobs_since_disposition_listed':False};bad('incomplete root prefix',lambda:ns['later_history'](Mem({**docs,ns['V12_PREFIX_HISTORY']['path']:incomplete}),ns['V12_PREFIX_HISTORY'],context,{'v12_prior_pool_provenance':lambda *a:None},json.loads))
 report={'schema':'persistent_string_promotion_v12_route_source_checks_v1','checks_passed':len(checks),'checks':checks,'candidate_sha256':hashlib.sha256(new.encode()).hexdigest(),'fictional_memory_and_source_metadata_only':True,'complete_actual_input_closure_executed':False,'payload_reads_or_hashes':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
 raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
 with(H/'source-checks.json').open('xb')as f:f.write(raw)
 print(json.dumps({'checks':len(checks),'report_sha256':hashlib.sha256(raw).hexdigest(),'candidate_sha256':report['candidate_sha256'],'full_port_complete':False}))
if __name__=='__main__':main()
