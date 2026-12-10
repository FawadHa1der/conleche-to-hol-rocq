"""Hash-consistent fictional regression of the independently confirmed V7 gap.

Only exact retained source files are loaded. Every fixture reference hashes its
actual in-memory bytes. I/O/process/network guards are installed before tests.
No actual gate, runner, process, compiler, archive or original evidence is read.
"""
from pathlib import Path
import ast
import hashlib
HERE=Path(__file__).resolve().parent
test_source=(HERE/'test_operational_v9.py').read_bytes()
S={'__name__':'_v8_components','__file__':str(HERE/'test_operational_v9.py')}
exec(compile(test_source,S['__file__'],'exec'),S)
globals().update({k:v for k,v in S.items() if not k.startswith('__')})
peer_path=CLOUD/'evidence/persistent-string-promotion-recovery-v7-receipt-parent-review-v1/test_parent.py'
peer_source=peer_path.read_bytes()
old_path=CLOUD/'evidence/persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py'
old_source=old_path.read_bytes()
assert hashlib.sha256(old_source).hexdigest()=='bafae6c6456f6100b9d35bac880a16b54c6de62c1bb0e2f19c5c068d2e65f5ea'
OLD={'__name__':'_frozen_V7_source'};exec(compile(old_source,str(old_path),'exec'),OLD)
F={'H':H,'L':LEGACY,'CLOUD':CLOUD,'FALSE':FALSE,'when':when,'encoded':encoded,
   'hashlib':hashlib,'json':json,'Path':PurePosixPath}
nodes=[n for n in ast.parse(peer_source).body if isinstance(n,(ast.FunctionDef,ast.ClassDef)) and n.name in {'Memory','fixture'}]
assert {n.name for n in nodes}=={'Memory','fixture'}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact independent counterexample fixture>','exec'),F)

def prepared(change=None,explicit=False,declared=True):
 m,r,context,parent=F['fixture'](explicit,declared)
 h=m.doc(r);job=h['jobs'][0];start=m.doc(job['launch_start']);outcome=m.doc(job['outcome']);collection=m.doc(job['collection'])
 receipts=[m.doc(v) for v in job['receipt_refs']]
 if change:change(job,start,outcome,receipts,h)
 job['receipt_refs']=[m.put('receipt-'+str(n)+'.json',receipt) for n,receipt in enumerate(receipts)]
 job['launch_start']=m.put('start.json',start);job['outcome']=m.put('outcome.json',outcome)
 collection['tool_result']['output']=encoded(outcome).decode();job['collection']=m.put('collection.json',collection)
 h['all_known_control_pids']=sorted({1010,*job['control_pids']})
 return m,m.put('history.json',h),context,parent
def execute(f,helper=H):
 m,r,context,parent=f
 return helper['later_history'](m,r,context,LEGACY,json.loads)

def checks():
 f=prepared(declared=False)
 old=execute(f,OLD)
 yes('frozen V7 counterexample reproduced without rewriting history',lambda:check(32002 not in old[1]))
 no('V8 rejects same hash-consistent omitted receipt parent',lambda:execute(f))
 f=prepared();r=execute(f)
 yes('unnamed but explicitly declared receipt parent accepted',lambda:check(32002 in r[1] and len(r[0])==2))
 yes('explicit named and declared runner accepted',lambda:check(32002 in execute(prepared(explicit=True))[1]))
 no('explicit named but undeclared runner rejected',lambda:execute(prepared(explicit=True,declared=False)))
 for value in (0,False,True,-1,32002.0,'32002',None):
  f=prepared(lambda j,s,o,rs,h,value=value:rs[0]['leader'].update(ppid=value))
  no('receipt parent strict positive primitive '+repr(value),lambda f=f:execute(f))
 def different(j,s,o,rs,h):
  j['control_pids'].append(32004);s['runner_pid']=o['runner_pid']=32004
 no('single named runner parent disagreement despite both controls listed',lambda:execute(prepared(different)))
 def identity(j,s,o,rs,h):s['runner_identity']={'pid':32002,'start_ticks':901}
 yes('single runner identity without scalar agrees with receipt parent',lambda:execute(prepared(identity)))
 def badidentity(j,s,o,rs,h):j['control_pids'].append(32004);s['runner_identity']={'pid':32004,'start_ticks':901}
 no('single named runner identity disagrees with receipt parent',lambda:execute(prepared(badidentity)))
 def mixed(j,s,o,rs,h):
  j['control_pids'].append(32004);s['runner_pid']=32002;o['runner_identity']={'pid':32004,'start_ticks':901}
 no('single scalar and identity in distinct records disagree',lambda:execute(prepared(mixed)))
 def multiple(j,s,o,rs,h):
  s['runner_pid']=o['runner_pid']=32002;j['control_pids'].append(32004)
  extra=clone(rs[0]);extra['leader'].update(pid=32005,pgrp=32005,ppid=32004,start_ticks=902)
  rs.append(extra);j['actual_command_count']=2
 multi=prepared(multiple);r=execute(multi)
 yes('multiple commands permit distinct explicitly declared runner parents',lambda:check(32002 in r[1] and 32004 in r[1] and len(r[0])==3))
 def omittedsecond(j,s,o,rs,h):multiple(j,s,o,rs,h);j['control_pids'].remove(32004)
 no('multiple commands reject second omitted parent',lambda:execute(prepared(omittedsecond)))
 def shared(j,s,o,rs,h):multiple(j,s,o,rs,h);rs[1]['leader']['ppid']=32002
 yes('multiple commands with a shared declared parent accepted',lambda:execute(prepared(shared)))
 m,rr,c,p=prepared();h=m.doc(rr);h['all_known_control_pids'].remove(32002);rr=m.put('history.json',h)
 no('exact final history control union must retain receipt parent',lambda:execute((m,rr,c,p)))
 leaders,pids,latest,sessions=execute(prepared())
 a=absence(leaders,pids,9,10);earliest=H['utc'](when(8));end=H['utc'](when(11))
 yes('final absence includes derived parent',lambda:H['validate_absence'](a,leaders,pids,earliest,end,LEGACY,a['schema']))
 omitted=clone(a);omitted['required_absent_pids'].remove(32002)
 no('final absence cannot omit derived runner parent',lambda:H['validate_absence'](omitted,leaders,pids,earliest,end,LEGACY,a['schema']))
 live=clone(a);live['observations']=[observation(pid=32002)]
 no('final absence rejects a live derived runner parent',lambda:H['validate_absence'](live,leaders,pids,earliest,end,LEGACY,a['schema']))
 def reverse(j,s,o,rs,h):s['runner_identity']={'pid':32002,'starttime':901};o['runner_pid']=32002
 yes('single runner alias consistent across records accepted',lambda:execute(prepared(reverse)))

def run():
 saved=barrier()
 try:checks()
 finally:
  for obj,name,value in reversed(saved):setattr(obj,name,value)
 return {'schema':'persistent_string_promotion_v8_receipt_parent_source_checks_v1','source_only':True,
  'source_pins':{**SOURCE_PINS,str(peer_path):hashlib.sha256(peer_source).hexdigest(),str(old_path):hashlib.sha256(old_source).hexdigest()},
  'all_fictional_document_references_hash_their_actual_bytes':True,'frozen_V7_counterexample_reproduced':True,
  'checks':RESULTS,'check_count':len(RESULTS),'all_passed':True,'actual_guard_runner_or_full_post_validator_invoked':False,
  'execution_authorization':False,**FALSE}
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
