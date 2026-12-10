"""Source-only fictional tests; never runs any guard, launcher or actual validator main.

All files read before the I/O barrier are explicit repository SOURCE inputs.
The full post-validator is represented by a routing spy in bundle fixtures;
real pure terminal/actual-peer/legacy predicates are executed separately.
These checks authenticate no actual success, resource, absence or provenance.
"""
import ast
import builtins
import copy
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import socket
import subprocess
import sys
import types

HERE=Path(__file__).resolve().parent
CLOUD=HERE.parents[1]
ROOT=CLOUD.parent.parent
SOURCE_PATHS={
 'helper':HERE/'recovery_operational_v9.py',
 'outer6':CLOUD/'evidence/launch-persistent-string-promotion-actual-v6.py',
 'guard6':CLOUD/'evidence/run-persistent-string-promotion-guard-v6.py',
 'outer7':CLOUD/'evidence/launch-persistent-string-promotion-actual-v9.py',
 'guard7':CLOUD/'evidence/run-persistent-string-promotion-guard-v9.py',
 'outer_fragment':HERE/'outer_v9_additions.py',
 'guard_fragment':HERE/'guard_v9_additions.py',
 'plan':CLOUD/'persistent-string-promotion-launcher-candidate-v9.json',
 'plan6':CLOUD/'persistent-string-promotion-launcher-candidate-v6.json',
 'post':CLOUD/'evidence/hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py',
 'peer':CLOUD/'evidence/hol-remaining100-completed-audit-post-capture-source-v2/actual-peer-contract.py',
 'capture':CLOUD/'evidence/hol-remaining100-completed-audit-post-capture-source-v2/capture.py',
 'loader':CLOUD/'evidence/hol-remaining100-completed-audit-post-capture-source-v2/exact-buffer-loader.py',
 'audit_guard':CLOUD/'evidence/guard-hol-remaining100-completed-audit-v3.py',
 'finalizer':CLOUD/'evidence/finalize-hol-completed-audit-root-v2.py',
}
SOURCES={name:path.read_bytes() for name,path in SOURCE_PATHS.items()}
SOURCE_PINS={str(SOURCE_PATHS[name]):hashlib.sha256(raw).hexdigest() for name,raw in SOURCES.items()}
def load_source(name):
 scope={'__name__':'_fictional_'+name,'__file__':str(SOURCE_PATHS[name])}
 exec(compile(SOURCES[name],scope['__file__'],'exec',dont_inherit=True,optimize=0),scope)
 return scope
H=load_source('helper'); POST=load_source('post'); PEER=load_source('peer')
LEGACY={'datetime':datetime,'re':re,'json':json,'same_json':H['same'],
        'strict_json_loads':POST['strict_json'],'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
PURE_NAMES={'require','integer','timestamp','prefix_timestamp','parse_proc_stat','validate_leader',
            'validate_absence','leader_union','exact_leaders','collected_pair','false_flags'}
exec(compile(ast.Module(body=[n for n in ast.parse(SOURCES['outer6']).body
 if isinstance(n,ast.FunctionDef) and n.name in PURE_NAMES],type_ignores=[]),'<exact V6 pure functions>','exec'),LEGACY)
RESULTS=[]
def yes(name,fn):
 fn();RESULTS.append({'name':name,'expected':'pass','passed':True})
def no(name,fn):
 try:fn()
 except (ValueError,KeyError,TypeError,IndexError,AttributeError):
  RESULTS.append({'name':name,'expected':'refuse','passed':True});return
 raise AssertionError('unexpected acceptance: '+name)
def check(value):
 if not value:raise AssertionError('fixture assertion')
def clone(value):return copy.deepcopy(value)
def encoded(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
def when(n):return '2035-01-01T00:%02d:%02d+00:00'%(n//60,n%60)
def ref(name):return {'path':str(ROOT/'verification/cloud/evidence/FICTIONAL_ONLY'/name),'sha256':hashlib.sha256(name.encode()).hexdigest()}
FALSE={'proof_acceptance':False,'full_port_complete':False}
def leader(n):return {'pid':n,'pgrp':n,'ppid':1,'rss_bytes':0,'start_ticks':n+100,'state':'S'}
def rawstat(pid,pgrp=None,start=500):
 fields=['S']+['0']*49;fields[1]='1';fields[2]=str(pid if pgrp is None else pgrp);fields[19]=str(start)
 return str(pid)+' (fictional) '+' '.join(fields)
def observation(pid=90000,pgrp=90001):return LEGACY['parse_proc_stat'](rawstat(pid,pgrp),pid)
class FictionalInputs:
 """Finite in-memory routing store; intentionally not a provenance implementation."""
 def __init__(self):self.docs={};self.raws={};self.pins={}
 def put(self,name,value):
  r=ref(name);self.docs[r['path']]=clone(value);self.raws[r['path']]=encoded(value);self.pins[r['path']]=r['sha256'];return r
 def at(self,r,value,raw=None):
  self.docs[r['path']]=clone(value);self.raws[r['path']]=encoded(value) if raw is None else raw;self.pins[r['path']]=r['sha256'];return r
 def raw(self,r):
  H['ref'](r);check(self.pins[r['path']]==r['sha256']);return self.raws[r['path']]
 def doc(self,r):self.raw(r);return self.docs[r['path']]
 def json(self,p,h=None):return self.doc({'path':str(p),'sha256':self.pins[str(p)] if h is None else h})
def absence(leaders,pids,start=3,end=4,schema='persistent_string_promotion_root_one_shot_absence_v7'):
 return {'schema':schema,'issuer':'root','started_utc':when(start),'finished_utc':when(end),
         'leaders':clone(leaders),'groups':sorted(x['pgrp'] for x in leaders),'required_absent_pids':sorted(set(pids)),
         'observations':[observation()],'members':[],'errors':[],'disappeared':[],**FALSE}

def source_checks():
 total=0
 for kind in ('outer','guard'):
  old=ast.parse(SOURCES[kind+'6']);new=ast.parse(SOURCES[kind+'7'])
  yes(kind+' complete V6 module prefix preserved',lambda:check(ast.dump(ast.Module(body=old.body[:-1],type_ignores=[]))==ast.dump(ast.Module(body=new.body[:len(old.body)-1],type_ignores=[]))))
  olddefs={n.name:ast.dump(n) for n in old.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
  newdefs={n.name:ast.dump(n) for n in new.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
  for name,value in olddefs.items():yes(kind+' unchanged definition '+name,lambda name=name,value=value:check(newdefs[name]==value))
  total+=len(olddefs)
  oldnames={t.id for n in old.body if isinstance(n,ast.Assign) for t in n.targets if isinstance(t,ast.Name)}
  extras=new.body[len(old.body)-1:]
  newnames={t.id for n in extras if isinstance(n,ast.Assign) for t in n.targets if isinstance(t,ast.Name)}
  yes(kind+' additive globals do not replace V6 globals',lambda:check(not oldnames&newnames))
  yes(kind+' final entry selects V7',lambda:check(isinstance(new.body[-1],ast.If) and ast.unparse(new.body[-1].body[0])=='main_v7()'))
 yes('44 unchanged definitions',lambda:check(total==44))
 plan=json.loads(SOURCES['plan']);base=json.loads(SOURCES['plan6'])
 yes('all18 actual anchors null',lambda:check(len(plan['actual_anchors'])==18 and all(v is None for v in plan['actual_anchors'].values())))
 for key in ('ready','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
  yes('plan false '+key,lambda key=key:check(plan[key] is False))
 for name in ('helper','post','peer','capture'):
  key='recovery' if name=='helper' else name
  yes('exact frozen module '+key,lambda key=key,name=name:check(plan['modules'][key]['sha256']==hashlib.sha256(SOURCES[name]).hexdigest()))
 yes('unchanged recipe ref',lambda:check(plan['recipe']==base['recipe']))
 for key in ('expected_request_sha256','concrete_recipe','command_argv','resource_contract'):
  yes('unchanged '+key,lambda key=key:check(plan[key]==base[key]))
 for kind in ('guard','outer'):
  yes(kind+' current plan literal',lambda kind=kind:check(hashlib.sha256(SOURCES['plan']).hexdigest().encode() in SOURCES[kind+'_fragment']))
 yes('guard current outer literal',lambda:check(hashlib.sha256(SOURCES['outer7']).hexdigest().encode() in SOURCES['guard_fragment']))
 yes('guard current helper literal',lambda:check(hashlib.sha256(SOURCES['helper']).hexdigest().encode() in SOURCES['guard_fragment']))
 tree=ast.parse(SOURCES['helper']);bundle=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='bundle_checks')
 text=ast.unparse(bundle)
 yes('unconditional full pinned post validate call',lambda:check("checked = post['validate'](capsule, captured)" in text and "need(same(checked, result)" in text))
 yes('complete peer and capture APIs are called',lambda:check("peer['validate_actual_peer']" in text and "peer['validate_capture_collection']" in text))
 outer=next(n for n in ast.parse(SOURCES['outer_fragment']).body if isinstance(n,ast.FunctionDef) and n.name=='preflight_v7')
 calls=[ast.unparse(n) for n in ast.walk(outer) if isinstance(n,ast.Call)]
 yes('last declared scan exists',lambda:check('scan_groups(result[\'leaders\'])' in calls))
 statements=[ast.unparse(n) for n in outer.body]
 finish=next(i for i,s in enumerate(statements) if s=='bindings = snapshot.finish()')
 yes('finish immediately before final scan',lambda:check(statements[finish+1]=="scan = scan_groups(result['leaders'])"))
 tail='\n'.join(statements[finish+2:])
 yes('no provenance or resource callbacks after scan',lambda:check(all(x not in tail for x in ('snapshot.json(', 'snapshot.file(', '.bind(', '.finish(', 'disk_usage(', 'memory_sample('))))
 yes('all replayed pins covered before recovery validation',lambda:check("v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])" in ast.unparse(outer)))

def primitive_checks():
 for value in (True,False,-1,1.0,'1',None):no('nat primitive refuses '+repr(value),lambda value=value:H['nat'](value,'fixture'))
 for value in (0,1,233):yes('nat accepts '+str(value),lambda value=value:H['nat'](value,'fixture'))
 for value in ('/x/../z','relative','/x//y','/x/./y','/x\\y','/x\x00y','/'):
  no('descriptor refuses '+repr(value),lambda value=value:H['ref']({'path':value,'sha256':'a'*64}))
 for value in ('Z'*64,'a'*63,None,False):no('digest refuses '+repr(value),lambda value=value:H['ref']({'path':'/fictional','sha256':value}))
 for value in ('2035-01-01T00:00:00','2035-01-01T00:00:00+01:00',False):no('UTC refuses '+str(value),lambda value=value:H['utc'](value))
 yes('strict JSON duplicate refuses',lambda:no('duplicate JSON actual parser',lambda:POST['strict_json']('{"x":1,"x":2}')))
 yes('typed JSON equality rejects bool integer',lambda:check(not H['same']({'x':True},{'x':1})))
 raw=b'{"fictional":true}';path=ref('memory')['path'];digest=hashlib.sha256(raw).hexdigest()
 class Reader:
  def bind(self,p,h):check(p==path and h==digest);return raw
  def read(self,p,h):check(p==path and h==digest);return raw
 r=Reader();i=H['Inputs'](r,r,{path:digest},POST['strict_json'])
 yes('finite memory reader full double read',lambda:check(i.doc({'path':path,'sha256':digest})=={'fictional':True}))
 no('memory reader refuses unlisted source',lambda:i.raw(ref('outside')))
 no('memory reader refuses changed expected hash',lambda:i.raw({'path':path,'sha256':'0'*64}))
 class Changed(Reader):
  def read(self,p,h):return b'changed'
 no('memory reader refuses independent reread mismatch',lambda:H['Inputs'](Changed(),r,{path:digest},POST['strict_json']).all())
 for pins in ({},False,{'/outside':'a'*64},{H['PYTHON']:'0'*64}):
  no('finite map domain '+repr(pins),lambda pins=pins:H['Inputs'](r,r,pins,POST['strict_json']))
 yes('only exact selected interpreter literal allowed',lambda:H['Inputs'](r,r,{H['PYTHON']:H['PYTHON_SHA']},POST['strict_json']))

def control_checks():
 start={'launcher_pid':300, 'runner_pid':301,'producer_pid':302,'recorded_utc':when(1),'started_utc':when(1),**FALSE}
 outcome={'launcher_pid':300,'runner_pid':301,'producer_pid':302,'started_utc':when(1),'finished_utc':when(2),**FALSE}
 def run(s=start,o=outcome,p=[300,301,302]):return H['later_control_pids'](s,o,p,H['utc'](when(0)),H['utc'](when(3)),LEGACY)
 yes('all scalar controls',run)
 for p in ([300],[300,301],[300,302],[301,302],[300,301,302,302],[True,301,302],[]):
  no('omitted invalid control union '+repr(p),lambda p=p:run(p=p))
 for key in ('launcher_pid','runner_pid','producer_pid'):
  o=clone(outcome);o[key]+=1;no('start outcome mismatch '+key,lambda o=o:run(o=o,p=[300,301,302,303]))
 for key,value in [('unknown_pid',400),('producer_pids',[400]),('runner_pids',[400]),('pid',400),('pids',[400]),('other_identity',{'pid':400})]:
  s=clone(start);s[key]=value;no('unknown process field '+key,lambda s=s:run(s=s,p=[300,301,302,400]))
 for key in ('all_known_launcher_pids','all_known_control_pids','control_pids','launcher_pids'):
  s=clone(start);s[key]=[300,302];yes('supported vector '+key,lambda s=s:run(s=s))
  s=clone(start);s[key]=[400];no('omitted vector '+key,lambda s=s:run(s=s))
 for tick in ('start_ticks','starttime'):
  s=clone(start);s['producer_identity']={'pid':302,tick:500,'raw_stat':rawstat(302)}
  yes('raw identity alias '+tick,lambda s=s:run(s=s))
  s=clone(s);s['producer_identity'][tick]=501;no('raw identity alias mismatch '+tick,lambda s=s:run(s=s))
 s=clone(start);s['runner_identity']={'pid':301,'start_ticks':500,'starttime':501};no('identity aliases disagree',lambda:run(s=s))
 s=clone(start);s['runner_identity']={'pid':399,'start_ticks':500};no('identity scalar differs',lambda:run(s=s,p=[300,301,302,399]))
 for key,value in [('recorded_utc',when(4)),('started_utc',when(0))]:
  s=clone(start);s[key]=value;no('start chronology '+key,lambda s=s:run(s=s))

def absence_checks():
 leaders=[leader(n) for n in range(1000,1234)];pids=list(range(300,316));a=absence(leaders,pids)
 def run(value):return H['validate_absence'](value,leaders,pids,H['utc'](when(2)),H['utc'](when(5)),LEGACY,a['schema'])
 yes('complete fictional234 leaders16 controls raw absence',lambda:run(a))
 mutations=[('missing leader',lambda x:x['leaders'].pop()),('missing group',lambda x:x['groups'].pop()),
 ('missing control',lambda x:x['required_absent_pids'].pop()),('reordered controls',lambda x:x['required_absent_pids'].reverse()),
 ('no observations',lambda x:x.update(observations=[])),('errors',lambda x:x.update(errors=['x'])),
 ('disappeared',lambda x:x.update(disappeared=[123])),('members',lambda x:x.update(members=[123])),
 ('extra field',lambda x:x.update(extra=True)),('wrong issuer',lambda x:x.update(issuer='peer')),
 ('proof',lambda x:x.update(proof_acceptance=True)),('full',lambda x:x.update(full_port_complete=True)),
 ('too early',lambda x:x.update(started_utc=when(1))),('too late',lambda x:x.update(finished_utc=when(6))),
 ('live predecessor group',lambda x:x.update(observations=[observation(pgrp=1000)])),
 ('live known control',lambda x:x.update(observations=[observation(pid=300)])),
 ('raw disagreement',lambda x:x['observations'][0].update(start_ticks=501)),
 ('duplicate observation',lambda x:x['observations'].append(clone(x['observations'][0])))]
 for name,mutate in mutations:
  x=clone(a);mutate(x);no('absence '+name,lambda x=x:run(x))

def ordinary_terminal(sid,code,begin,end,pid):
 o={'schema':'fictional_outcome','started_utc':when(begin),'finished_utc':when(end),
    'outer_exit_code':code,'launcher_pid':pid,'runner_pid':pid+1,'producer_pid':pid+2,**FALSE}
 c={'schema':'fictional_collection','recorded_utc':when(end+1),'session_id':sid,'tool':'write_stdin',
    'arguments':{'session_id':sid},'tool_result':{'exit_code':code,'chunk_id':'fictional','wall_time_seconds':0,
    'output':encoded(o).decode()},**FALSE}
 s={'launcher_pid':pid,'runner_pid':pid+1,'producer_pid':pid+2,'recorded_utc':when(begin),**FALSE}
 return c,o,s
def history_fixture(failed=False):
 i=FictionalInputs();disp=i.put('disposition',{'scope':'fictional'});ctx={'leaders':[leader(1000)],'pids':[1010],
    'sessions':{42729,2664,50000},'receipt_paths':{ref('oldreceipt')['path']},'after':H['utc'](when(0)),'disposition':disp}
 jobs=[]
 for idx,code in enumerate(([1,0] if failed else [0])):
  sid=60000+idx;begin=2+idx*10;end=7+idx*10;pid=2000+10*idx
  c,o,s=ordinary_terminal(sid,code,begin,end,pid)
  r={'schema':1,'runner_sha256':LEGACY['RUNNER_SHA'],'scope':'command execution evidence only',
     'exit_code':code,'status':'command_failed' if code else 'command_passed_not_proof_accepted',
     'started_utc':when(begin+1),'finished_utc':when(end-1),'leader':{**leader(pid+3),'ppid':pid+1},**FALSE}
  jobs.append({'session_id':sid,'role':'whole_failed_generation_preservation' if idx else 'ordinary_proof_or_audit',
    'collection':i.put('collection'+str(idx),c),'outcome':i.put('outcome'+str(idx),o),'launch_start':i.put('start'+str(idx),s),
    'collection_schema':'fictional_collection','outcome_schema':'fictional_outcome','exit_code':code,
    'receipt_refs':[i.put('receipt'+str(idx),r)],'actual_command_count':1,'all_command_receipts_listed':True,
    'control_pids':[pid,pid+1,pid+2],'preservation':None})
 if failed:
  manifest=i.put('whole-generation-manifest',{'fictional_metadata_only':True})
  review={'schema':'persistent_string_promotion_later_failure_preservation_review_v7','reviewer':'fictional-peer',
   'recorded_utc':when(20),'failed_collection':jobs[0]['collection'],'whole_generation_manifest':manifest,
   'preservation_collections':[jobs[1]['collection']],
   'checked_files':{r['path']:r['sha256'] for r in (jobs[0]['collection'],manifest,jobs[1]['collection'])},
   'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'blocking_findings':[],**FALSE}
  record={'schema':'persistent_string_promotion_later_failure_preservation_v7','issuer':'root','recorded_utc':when(21),
   'failed_session':60000,'failed_collection':jobs[0]['collection'],'whole_generation_manifest':manifest,
   'whole_generation_preserved':True,'originals_unchanged':True,'usable_as_origin':False,'preserved_by_sessions':[60001],
   'independent_review':i.put('preservation-peer',review),**FALSE}
  jobs[0]['preservation']=i.put('preservation',record)
 history={'schema':'persistent_string_promotion_post_disposition_history_v7','issuer':'root','recorded_utc':when(22),
 'root_disposition':disp,'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'jobs':jobs,
 'all_known_control_pids':sorted({1010,*[p for j in jobs for p in j['control_pids']]}),**FALSE}
 r=i.put('history',history);return i,r,ctx
def history_checks():
 def run(f):i,r,c=f;return H['later_history'](i,r,c,LEGACY,POST['strict_json'])
 yes('one actual-shaped fictional later terminal',lambda:check(len(run(history_fixture())[0])==2))
 yes('failed generation plus explicit successful preservation job',lambda:check(len(run(history_fixture(True))[0])==3))
 def mutate(name,fn,failed=False):
  f=history_fixture(failed);fn(f[0],f[0].doc(f[1]),f[2]);no('later '+name,lambda:run(f))
 mutate('lost42729 cannot reenter',lambda i,h,c:h['jobs'][0].update(session_id=42729))
 mutate('zero command',lambda i,h,c:h['jobs'][0].update(actual_command_count=0,receipt_refs=[]))
 mutate('bool command count',lambda i,h,c:h['jobs'][0].update(actual_command_count=True))
 mutate('omitted receipts',lambda i,h,c:h['jobs'][0].update(all_command_receipts_listed=False))
 mutate('unknown receipt count',lambda i,h,c:h['jobs'][0].update(actual_command_count=2))
 mutate('duplicate receipt',lambda i,h,c:h['jobs'][0].update(receipt_refs=h['jobs'][0]['receipt_refs']*2,actual_command_count=2))
 mutate('unknown role',lambda i,h,c:h['jobs'][0].update(role='inferred_preservation'))
 mutate('omitted producer',lambda i,h,c:h['jobs'][0]['control_pids'].pop())
 mutate('omitted global control',lambda i,h,c:h['all_known_control_pids'].pop())
 mutate('extra global control',lambda i,h,c:h['all_known_control_pids'].append(777))
 mutate('incomplete jobs assertion',lambda i,h,c:h.update(all_jobs_since_disposition_listed=False))
 mutate('history predates jobs',lambda i,h,c:h.update(recorded_utc=when(3)))
 mutate('root false flag',lambda i,h,c:h.update(proof_acceptance=True))
 mutate('extra history key',lambda i,h,c:h.update(extra=1))
 mutate('receipt bool schema',lambda i,h,c:i.doc(h['jobs'][0]['receipt_refs'][0]).update(schema=True))
 mutate('receipt wrong runner',lambda i,h,c:i.doc(h['jobs'][0]['receipt_refs'][0]).update(runner_sha256='0'*64))
 mutate('receipt proof acceptance',lambda i,h,c:i.doc(h['jobs'][0]['receipt_refs'][0]).update(proof_acceptance=True))
 mutate('receipt terminal status',lambda i,h,c:i.doc(h['jobs'][0]['receipt_refs'][0]).update(status='command_failed'))
 mutate('receipt outside interval',lambda i,h,c:i.doc(h['jobs'][0]['receipt_refs'][0]).update(finished_utc=when(9)))
 mutate('terminal output drift',lambda i,h,c:i.doc(h['jobs'][0]['collection'])['tool_result'].update(output='{}'))
 mutate('terminal not collected',lambda i,h,c:i.doc(h['jobs'][0]['collection']).update(tool='exec_command'))
 mutate('start launcher mismatch',lambda i,h,c:i.doc(h['jobs'][0]['launch_start']).update(launcher_pid=2001))
 mutate('failed without preservation',lambda i,h,c:h['jobs'][0].update(preservation=None),True)
 mutate('preservation cannot use failed session',lambda i,h,c:i.doc(h['jobs'][0]['preservation']).update(preserved_by_sessions=[60000]),True)
 mutate('preservation cannot use unlisted session',lambda i,h,c:i.doc(h['jobs'][0]['preservation']).update(preserved_by_sessions=[60002]),True)
 mutate('whole generation required',lambda i,h,c:i.doc(h['jobs'][0]['preservation']).update(whole_generation_preserved=False),True)
 mutate('preserved generation remains unusable',lambda i,h,c:i.doc(h['jobs'][0]['preservation']).update(usable_as_origin=True),True)
 mutate('independent preservation reviewer',lambda i,h,c:i.doc(i.doc(h['jobs'][0]['preservation'])['independent_review']).update(reviewer='root'),True)
 mutate('preservation peer complete anchors',lambda i,h,c:i.doc(i.doc(h['jobs'][0]['preservation'])['independent_review'])['checked_files'].clear(),True)
 mutate('preservation role must be explicit',lambda i,h,c:h['jobs'][1].update(role='ordinary_proof_or_audit'),True)
 mutate('preservation future review',lambda i,h,c:i.doc(i.doc(h['jobs'][0]['preservation'])['independent_review']).update(recorded_utc=when(25)),True)

def boundary_checks():
 i=FictionalInputs();d=i.put('disp',{});h=i.put('hist',{});b=i.put('baseline',{});a=i.put('absence',{})
 r=ref('boundary');gate={'auditor_bundle':{'root_disposition':d},'fresh_root_absence':a,'issued_utc':when(6)}
 v={'schema':'persistent_string_promotion_v7_independent_final_boundary_review_v1','reviewer':'fictional-peer',
 'recorded_utc':when(5),'scope':'complete_post_disposition_serial_boundary_only_not_compiler_or_proof_acceptance',
 'blocking_findings':[],'checked_files':dict(i.pins),'root_auditor_disposition':d,'historical_baseline':b,
 'post_disposition_history':h,'final_root_absence':a,'compiler_launch_authorized':False,**FALSE}
 for key in ('actual_boundary_review_passed','all_jobs_since_disposition_listed','all_command_receipts_listed',
 'complete_leader_and_control_union_verified','raw_absence_reparsed','failed_generations_preserved_and_unusable'):v[key]=True
 i.at(r,v)
 def run():return H['boundary_review'](i,r,gate,h,b,H['utc'](when(4)))
 yes('exact independent fictional final boundary',run)
 for key in ('compiler_launch_authorized','proof_acceptance','full_port_complete'):
  old=i.docs[r['path']];i.docs[r['path']]=clone(v);i.docs[r['path']][key]=True
  no('boundary refuses authority '+key,run);i.docs[r['path']]=old
 for key in ('actual_boundary_review_passed','all_jobs_since_disposition_listed','all_command_receipts_listed','complete_leader_and_control_union_verified','raw_absence_reparsed','failed_generations_preserved_and_unusable'):
  old=i.docs[r['path']];i.docs[r['path']]=clone(v);i.docs[r['path']][key]=False
  no('boundary requires '+key,run);i.docs[r['path']]=old
 for name,mut in [('root reviewer',lambda x:x.update(reviewer='root')),('missing pin',lambda x:x['checked_files'].pop(b['path'])),
 ('extra pin',lambda x:x['checked_files'].update({ref('extra')['path']:'a'*64})),('wrong reference',lambda x:x.update(final_root_absence=b)),
 ('too early',lambda x:x.update(recorded_utc=when(3))),('too late',lambda x:x.update(recorded_utc=when(7))),('unknown field',lambda x:x.update(extra=1))]:
  old=i.docs[r['path']];i.docs[r['path']]=clone(v);mut(i.docs[r['path']]);no('boundary '+name,run);i.docs[r['path']]=old

def barrier():
 def denied(*args,**kwargs):raise AssertionError('forbidden I/O/environment/process call in source-only fixture')
 saved=[]
 for obj,names in [(builtins,['open']), (io,['open']), (os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
                   (subprocess,['Popen','run','call','check_call','check_output']), (socket,['socket','create_connection']),
                   (Path,['open','read_bytes','read_text','write_bytes','write_text','exists','is_file','is_dir','resolve','stat','lstat','iterdir','mkdir'])]:
  for name in names:
   if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
 return saved
def run_all():
 saved=barrier()
 try:
  source_checks();primitive_checks();control_checks();absence_checks();history_checks();boundary_checks()
 finally:
  for obj,name,value in reversed(saved):setattr(obj,name,value)
 return {'schema':'persistent_string_promotion_v7_fictional_source_checks_v1','source_only':True,
  'actual_guard_or_outer_run':False,'actual_full_post_validator_run':False,'fictional_checks':len(RESULTS),
  'all_passed':True,'source_pins':SOURCE_PINS,'checks':RESULTS,'proof_acceptance':False,'full_port_complete':False}
if __name__=='__main__':print(json.dumps(run_all(),sort_keys=True,indent=2))
