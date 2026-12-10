"""Independent V8 parent regression on true-hash fictional documents only."""
import ast, copy, datetime, hashlib, json, re
from pathlib import Path, PurePosixPath
ROOT=Path('/workspace/conleche-to-hol-rocq');CLOUD=ROOT/'verification/cloud';E=CLOUD/'evidence'
old=E/'persistent-string-promotion-recovery-gate-source-v7/recovery_operational_v7.py'
new=E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'
fixture=E/'persistent-string-promotion-recovery-v7-receipt-parent-review-v1/test_parent.py'
legacy=E/'launch-persistent-string-promotion-actual-v6.py'
buffers={str(p):p.read_bytes() for p in [old,new,fixture,legacy]}
assert hashlib.sha256(buffers[str(new)]).hexdigest()=='bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204'
H={'__name__':'_independent_V8_pure'};V7={'__name__':'_frozen_V7_pure'}
exec(compile(buffers[str(new)],str(new),'exec'),H);exec(compile(buffers[str(old)],str(old),'exec'),V7)
L={'datetime':datetime,'re':re,'json':json,'same_json':H['same'],'strict_json_loads':json.loads,
   'RUNNER_SHA':'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
names={'require','integer','timestamp','prefix_timestamp','parse_proc_stat','validate_leader','validate_absence','leader_union','exact_leaders','collected_pair','false_flags'}
exec(compile(ast.Module(body=[n for n in ast.parse(buffers[str(legacy)]).body if isinstance(n,ast.FunctionDef) and n.name in names],type_ignores=[]),'<pure legacy>','exec'),L)
FALSE={'proof_acceptance':False,'full_port_complete':False}
when=lambda n:'2040-01-01T00:00:%02d+00:00'%n
encoded=lambda v:json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False).encode()
F={'H':H,'L':L,'CLOUD':CLOUD,'FALSE':FALSE,'when':when,'encoded':encoded,'hashlib':hashlib,'json':json,'Path':PurePosixPath}
nodes=[n for n in ast.parse(buffers[str(fixture)]).body if isinstance(n,(ast.ClassDef,ast.FunctionDef)) and n.name in {'Memory','fixture'}]
assert len(nodes)==2
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<independent original true-hash fixture>','exec'),F)
checks=[]

def run(name,want,fn):
    try:fn()
    except (ValueError,RuntimeError,KeyError,TypeError) as error:
        if want:raise AssertionError(name+': '+str(error)) from error
        checks.append({'name':name,'expected':'refusal','passed':True})
    else:
        if not want:raise AssertionError(name+': unexpectedly accepted')
        checks.append({'name':name,'expected':'acceptance','passed':True})

def prepared(mutate=None,declared=True):
    m,r,context,parent=F['fixture'](False,declared)
    history=m.doc(r);job=history['jobs'][0]
    start=m.doc(job['launch_start']);outcome=m.doc(job['outcome']);collection=m.doc(job['collection'])
    receipts=[m.doc(v) for v in job['receipt_refs']]
    if mutate:mutate(job,start,outcome,receipts)
    job['receipt_refs']=[m.put('receipt-%d.json'%i,v) for i,v in enumerate(receipts)]
    job['actual_command_count']=len(receipts)
    job['launch_start']=m.put('start.json',start);job['outcome']=m.put('outcome.json',outcome)
    collection['tool_result']['output']=encoded(outcome).decode();job['collection']=m.put('collection.json',collection)
    history['all_known_control_pids']=sorted({1010,*job['control_pids']})
    return m,m.put('history.json',history),context

def evaluate(f,helper=H):
    m,r,c=f
    return helper['later_history'](m,r,c,L,json.loads)

def contains(f,parents):
    result=evaluate(f)
    assert all(p in result[1] for p in parents)
    return result

run('unchanged V7 still exposes preserved omission',True,lambda:(_ for _ in ()).throw(ValueError()) if 32002 in evaluate(prepared(declared=False),V7)[1] else None)
run('V8 rejects exact omitted parent witness',False,lambda:evaluate(prepared(declared=False)))
run('unnamed declared positive parent reaches final control union',True,lambda:contains(prepared(),[32002]))
for value in [0,-1,True,False,32002.0,'32002',None]:
    run('parent primitive positive '+repr(value),False,lambda value=value:evaluate(prepared(lambda j,s,o,rs:rs[0]['leader'].update(ppid=value))))
run('missing receipt parent key',False,lambda:evaluate(prepared(lambda j,s,o,rs:rs[0]['leader'].pop('ppid'))))
def named(j,s,o,rs):s['runner_pid']=o['runner_pid']=32002
run('single named scalar agrees with receipt',True,lambda:contains(prepared(named),[32002]))
def identity(j,s,o,rs):s['runner_identity']={'pid':32002,'start_ticks':901}
run('single named identity agrees with receipt',True,lambda:contains(prepared(identity),[32002]))
def alias(j,s,o,rs):s['runner_pid']=32002;o['runner_identity']={'pid':32002,'starttime':901}
run('single cross-record scalar identity agreement',True,lambda:contains(prepared(alias),[32002]))
def wrongnamed(j,s,o,rs):j['control_pids'].append(32004);s['runner_pid']=o['runner_pid']=32004
run('single scalar mismatch even with both PIDs declared',False,lambda:evaluate(prepared(wrongnamed)))
def wrongidentity(j,s,o,rs):j['control_pids'].append(32004);o['runner_identity']={'pid':32004,'start_ticks':901}
run('single identity mismatch even with both PIDs declared',False,lambda:evaluate(prepared(wrongidentity)))
def conflicting(j,s,o,rs):j['control_pids'].append(32004);s['runner_pid']=32002;o['runner_identity']={'pid':32004,'starttime':901}
run('single scalar and identity conflict across records',False,lambda:evaluate(prepared(conflicting)))
def multi(j,s,o,rs):
    named(j,s,o,rs);j['control_pids'].append(32004)
    second=copy.deepcopy(rs[0]);second['leader'].update(pid=32005,pgrp=32005,ppid=32004,start_ticks=902);rs.append(second)
run('two commands with distinct declared parents',True,lambda:contains(prepared(multi),[32002,32004]))
def shared(j,s,o,rs):multi(j,s,o,rs);rs[1]['leader']['ppid']=32002
run('two commands with shared declared parent',True,lambda:contains(prepared(shared),[32002]))
def omitsecond(j,s,o,rs):multi(j,s,o,rs);j['control_pids'].remove(32004)
run('second command parent cannot be omitted',False,lambda:evaluate(prepared(omitsecond)))
def zero_second(j,s,o,rs):multi(j,s,o,rs);rs[1]['leader']['ppid']=0
run('second command parent stays positive',False,lambda:evaluate(prepared(zero_second)))
def reordered(j,s,o,rs):multi(j,s,o,rs);rs.reverse()
run('distinct parent union independent of receipt order',True,lambda:contains(prepared(reordered),[32002,32004]))
def bool_named(j,s,o,rs):multi(j,s,o,rs);s['runner_pid']=o['runner_pid']=True
run('multi-command still rejects boolean named control',False,lambda:evaluate(prepared(bool_named)))
f=prepared(multi);m,r,c=f;history=m.doc(r);history['all_known_control_pids'].remove(32004);r=m.put('history.json',history)
run('history global union cannot drop a second parent',False,lambda:evaluate((m,r,c)))
result=contains(prepared(multi),[32002,32004]);leaders,pids,latest,sessions=result
fields=['S']+['0']*49;fields[1]='1';fields[2]='90001';fields[19]='77'
row=L['parse_proc_stat']('90000 (fictional) '+' '.join(fields),90000)
absence={'schema':'persistent_string_promotion_root_one_shot_absence_v7','issuer':'root','started_utc':when(9),'finished_utc':when(10),
 'leaders':leaders,'groups':sorted(v['pgrp'] for v in leaders),'required_absent_pids':pids,'observations':[row],
 'members':[],'errors':[],'disappeared':[],**FALSE}
check_absence=lambda a:H['validate_absence'](a,leaders,pids,H['utc'](when(8)),H['utc'](when(11)),L,absence['schema'])
run('complete final absence carries both receipt parents',True,lambda:check_absence(absence))
bad=copy.deepcopy(absence);bad['required_absent_pids'].remove(32004)
run('final absence cannot drop second parent',False,lambda:check_absence(bad))
for pid in [32002,32004]:
    bad=copy.deepcopy(absence);bad['observations']=[L['parse_proc_stat'](str(pid)+' (fictional) '+' '.join(fields),pid)]
    run('live recorded receipt parent '+str(pid),False,lambda bad=bad:check_absence(bad))
print(json.dumps({'schema':'persistent_string_promotion_v8_independent_parent_checks_v1','all_passed':True,
 'positive':sum(x['expected']=='acceptance' for x in checks),'refusal':sum(x['expected']=='refusal' for x in checks),'checks':checks,
 'source_pins':{p:hashlib.sha256(b).hexdigest() for p,b in buffers.items()},
 'all_fictional_document_references_match_actual_bytes':True,'actual_metadata_or_process_read':False,
 'actual_guard_runner_or_full_post_validator_executed':False,'execution_authorization':False,
 'proof_acceptance':False,'full_port_complete':False},sort_keys=True,indent=2))
