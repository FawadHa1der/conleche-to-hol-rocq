"""Pure gate-construction tests with an explicit preparation/validation routing spy.

These checks do not validate actual history, provenance, absence or source
authority. Production materialize must call its unmodified pinned validator.
"""
import ast
import builtins
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import subprocess

HERE=Path(__file__).resolve().parent
source=(HERE/'materialize_boundary.py').read_bytes()
B={'__name__':'_issuance_source_fixture'};exec(compile(source,str(HERE/'materialize_boundary.py'),'exec'),B)
cases=[]
def check(v):
 if not v:raise AssertionError('fixture assertion')
def yes(name,f):f();cases.append({'name':name,'expected':'pass','passed':True})
def no(name,f):
 try:f()
 except (ValueError,KeyError,TypeError):cases.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
def when(n):return '2035-01-01T00:00:%02d+00:00'%n

def fixture(change=None,validator_refuses=False):
 values={};descriptors={}
 for name in ('final-absence','independent-boundary'):
  p=B['OUTPUT']+'/'+name+'.json';raw=B['encode']({'fictional':name})
  values[p]=raw;descriptors[name]={'path':p,'sha256':hashlib.sha256(raw).hexdigest()}
 memory=B['Memory']({p:hashlib.sha256(raw).hexdigest()for p,raw in values.items()},values)
 history={'schema':'fictional-history','complete':True};hr=memory.add_history(history)
 prepared={'history':history,'history_ref':hr}
 plan={'base_plan':{'path':B['CLOUD']+'/fictional-base-plan.json','sha256':'a'*64},'destinations':{'fictional':'unchanged'}}
 base={'recipe':{'sha256':'b'*64},'expected_request_sha256':'c'*64,'concrete_recipe':{'path':B['CLOUD']+'/fictional-concrete.json','sha256':'d'*64},
       'command_argv':['fictional-producer'],'resource_contract':{'fictional':True}}
 binding={'auditor_bundle':{'fictional':'auditor bundle'}}
 issuance={'schema':'persistent_string_promotion_v8_root_boundary_issuance_v1','issuer':'root','issued_utc':when(20),
   'one_shot':True,'serial_slot_assigned':True,'fresh_root_absence':descriptors['final-absence'],
   'independent_boundary_review':descriptors['independent-boundary'],'proof_acceptance':False,'full_port_complete':False}
 events=[]
 def validate(snapshot,bound,gate,gate_ref,p,b,previous,legacy,modules):
  events.append('full-pinned-validator-routing-spy')
  check(isinstance(snapshot,B['RetainedSnapshot']) and snapshot.memory is memory and bound is memory and p is plan and b is base)
  check(gate['input_refs']==memory.pins and gate['post_disposition_history']==hr)
  check(gate_ref['path']==B['GATE_PATH'] and gate_ref['sha256']==hashlib.sha256(B['encode'](gate)).hexdigest())
  if validator_refuses:raise ValueError('fictional full validator refusal')
  return {'fictional_full_boundary_spy':True,'proof_acceptance':False,'full_port_complete':False}
 modules={'recovery':{'validate':validate}}
 def prepare(b,buffers):
  events.append('preparation-routing-spy');check(b is binding);return prepared,memory,modules,{},plan,base,{}
 old=B['prepare'];B['prepare']=prepare
 try:
  if change:change(issuance,binding,memory)
  result=B['materialize'](binding,{},issuance)
 finally:B['prepare']=old
 return result,events

def tests():
 result,events=fixture()
 yes('materialization routes preparation then full validator',lambda:check(events==['preparation-routing-spy','full-pinned-validator-routing-spy']))
 yes('output scheduling gate has exactly26 V7 fields',lambda:check(len(result['gate'])==26 and result['gate']['schema']=='persistent_string_promotion_root_recovery_one_shot_schedule_v7'))
 yes('V8 source controls selected without changing evidence protocol',lambda:check(result['gate']['guard']==B['ref']('guard') and result['gate']['launcher']==B['ref']('outer') and result['gate']['plan']==B['ref']('plan')))
 yes('root26 gate canonical bytes determine exact output hash',lambda:check(result['gate_ref']['sha256']==hashlib.sha256(B['encode'](result['gate'])).hexdigest()))
 yes('actual guard remains uninvoked and exact-buffer dispatch required',lambda:check(result['actual_guard_invoked']is False and result['root_reviewed_exact_buffer_dispatch_still_required']is True))
 yes('guard source and sole gate arguments preserved',lambda:check(result['guard_source']==B['ref']('guard') and result['guard_arguments']==[B['GATE_PATH'],result['gate_ref']['sha256']]))
 yes('materializer returns no compiler or proof authority',lambda:check(all(result[k]is False for k in ('compiler_launch_authorized','proof_acceptance','full_port_complete','physical_identity_or_current_absence_observed'))))
 yes('gate does not self-pin its new bytes',lambda:check(B['GATE_PATH']not in result['gate']['input_refs']))
 no('full pinned validator rejection propagates',lambda:fixture(validator_refuses=True))
 for key in ('one_shot','serial_slot_assigned'):
  for v in (False,1,None):no('root issuance literal true '+key+' '+repr(v),lambda key=key,v=v:fixture(lambda i,b,m:i.update({key:v})))
 for key in ('proof_acceptance','full_port_complete'):
  for v in (True,0,None):no('root issuance literal false '+key+' '+repr(v),lambda key=key,v=v:fixture(lambda i,b,m:i.update({key:v})))
 for value in (None,'2035-01-01T00:00:20','2035-01-01T00:00:20+01:00'):
  no('issuance UTC '+str(value),lambda value=value:fixture(lambda i,b,m:i.update(issued_utc=value)))
 no('wrong root issuer',lambda:fixture(lambda i,b,m:i.update(issuer='peer')))
 no('wrong issuance schema',lambda:fixture(lambda i,b,m:i.update(schema='ordinary-gate')))
 no('extra issuance authority field',lambda:fixture(lambda i,b,m:i.update(compiler_launch_authorized=True)))
 for key in ('fresh_root_absence','independent_boundary_review'):
  no('missing '+key,lambda key=key:fixture(lambda i,b,m:i.pop(key)))
  no('null '+key,lambda key=key:fixture(lambda i,b,m:i.update({key:None})))
  no('unlisted '+key,lambda key=key:fixture(lambda i,b,m:i[key].update(path=B['OUTPUT']+'/missing.json')))
 tree=ast.parse(source)
 materialize=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='materialize')
 prepare=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='prepare')
 yes('production construction unconditionally invokes V8 full validate',lambda:check("checked['recovery']['validate']"in ast.unparse(materialize)))
 yes('production preparation invokes full auditor bundle and later history',lambda:check("h['bundle_checks']"in ast.unparse(prepare) and "h['later_history']"in ast.unparse(prepare)))
 yes('production preparation replays actual pinned historical recipe and predecessors',lambda:check("legacy['verify_recipe']"in ast.unparse(prepare) and "legacy['predecessors']"in ast.unparse(prepare)))

saved=[]
def denied(*a,**k):raise AssertionError('forbidden I/O/environment/process/network in issuance fixtures')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
                  (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
                  (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
 for name in names:
  if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:tests()
finally:
 for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_builder_issuance_source_checks_v1','source_only':True,
 'source_sha256':hashlib.sha256(source).hexdigest(),'check_count':len(cases),'checks':cases,'all_passed':True,
 'routing_spies':['preparation','full pinned V8 validation'],'complete_actual_boundary_validated':False,
 'actual_gate_written_or_activated':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
