"""Independent source-only checks; fictional bytes, no operational file reads.

Read only three explicitly pinned source files before the deny-I/O boundary.
The full pinned V8 later_history and unchanged V6 receipt/terminal helpers run
against fictional hash-consistent JSON. This is not an actual boundary review.
"""
import ast
import builtins
import copy
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import socket
import subprocess

ROOT=Path('/workspace/conleche-to-hol-rocq')
E=ROOT/'verification/cloud/evidence'
SOURCE=E/'persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py'
HELPER=E/'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py'
LEGACY=E/'launch-persistent-string-promotion-actual-v6.py'
PINS={str(SOURCE):'917a3aa73b133d580765bf58b9c7577ae9d7e403cb9e6849b9541cfc9b353bff',
      str(HELPER):'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
      str(LEGACY):'15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'}
SOURCES={p:Path(p).read_bytes() for p in PINS}
for p,h in PINS.items():assert hashlib.sha256(SOURCES[p]).hexdigest()==h,p
B={'__name__':'_independent_memory'}
exec(compile(SOURCES[str(SOURCE)],str(SOURCE),'exec'),B)
H={'__name__':'_independent_v8'}
exec(compile(SOURCES[str(HELPER)],str(HELPER),'exec'),H)
legacy_names=set('parse_proc_stat validate_leader validate_absence require integer timestamp prefix_timestamp false_flags leader_union exact_leaders collected_pair'.split())
nodes=[n for n in ast.parse(SOURCES[str(LEGACY)]).body if isinstance(n,ast.Assign) or isinstance(n,ast.FunctionDef) and n.name in legacy_names]
assert {n.name for n in nodes if isinstance(n,ast.FunctionDef)}==legacy_names
L={'Path':B['Path'],'datetime':datetime,'hashlib':hashlib,'json':json,'re':re,
   'strict_json_loads':lambda x:B['strict_json'](x.encode() if type(x)is str else x),'same_json':H['same']}
exec(compile(ast.Module(body=nodes,type_ignores=[]),'<exact V6 source subset>','exec'),L)
CASES=[]
def yes(name,fn):
    fn();CASES.append({'name':name,'expected':'accept','passed':True})
def no(name,fn,part=None):
    try:fn()
    except (ValueError,TypeError,KeyError) as error:
        if part is not None:assert part in str(error),(name,str(error),part)
        CASES.append({'name':name,'expected':'refuse','passed':True,'error':str(error)});return
    raise AssertionError('unexpected acceptance: '+name)
def check(value):assert value
def stamp(second):return '2035-01-01T00:00:%02d+00:00'%second
def fpath(name):return str(E/'FICTIONAL_INDEPENDENT_BOUNDARY'/name)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def leader(pid,parent):return dict(pid=pid,pgrp=pid,ppid=parent,rss_bytes=4096,start_ticks=pid*10,state='S')
def model(count=1):
    specs=[]
    for index in range(count):
        tick=index*5;launcher=1000+index*10;runner=launcher+1;pid=launcher+2
        start=dict(schema='fictional_start',started_utc=stamp(tick+1),recorded_utc=stamp(tick+1),launcher_pid=launcher,proof_acceptance=False,full_port_complete=False)
        outcome=dict(schema='fictional_outcome',started_utc=stamp(tick+1),finished_utc=stamp(tick+4),outer_exit_code=0,launcher_pid=launcher,runner_pid=runner,control_pids=[launcher,runner],proof_acceptance=False,full_port_complete=False)
        receipt=dict(schema=1,runner_sha256=L['RUNNER_SHA'],scope='command execution evidence only',status='command_passed_not_proof_accepted',exit_code=0,started_utc=stamp(tick+2),finished_utc=stamp(tick+3),leader=leader(pid,runner),proof_acceptance=False,full_port_complete=False)
        specs.append(dict(session=2000+index,control=[launcher,runner],start=start,outcome=outcome,receipts=[receipt],collected=stamp(tick+5),preservation=None))
    return specs
def evaluate(specs=None,mutate_history=None):
    specs=model() if specs is None else specs;buffers={}
    def put(name,value):
        path=fpath(name);raw=B['encode'](value);buffers[path]=raw;return dict(path=path,sha256=sha(raw))
    disposition=put('disposition.json',dict(fictional=True))
    jobs=[]
    for i,sp in enumerate(specs):
        collection=dict(schema='fictional_collection',recorded_utc=sp['collected'],session_id=sp['session'],tool='write_stdin',arguments=dict(session_id=sp['session']),tool_result=dict(exit_code=0,chunk_id='fictional',wall_time_seconds=0.01,output=B['encode'](sp['outcome']).decode()),proof_acceptance=False,full_port_complete=False)
        jobs.append(dict(session_id=sp['session'],role='ordinary_proof_or_audit',collection=put('collection-%s.json'%i,collection),outcome=put('outcome-%s.json'%i,sp['outcome']),launch_start=put('start-%s.json'%i,sp['start']),collection_schema='fictional_collection',outcome_schema='fictional_outcome',exit_code=0,receipt_refs=[put('receipt-%s-%s.json'%(i,j),v) for j,v in enumerate(sp['receipts'])],actual_command_count=len(sp['receipts']),all_command_receipts_listed=True,control_pids=sp['control'],preservation=sp['preservation']))
    history=dict(schema='persistent_string_promotion_post_disposition_history_v7',issuer='root',recorded_utc=stamp(len(specs)*5+1),root_disposition=disposition,all_jobs_since_disposition_listed=True,all_command_receipts_listed=True,jobs=jobs,all_known_control_pids=sorted({99,*[p for sp in specs for p in sp['control']]}),proof_acceptance=False,full_port_complete=False)
    if mutate_history:mutate_history(history)
    history_ref=put('history.json',history)
    memory=B['Memory']({p:sha(v)for p,v in buffers.items()},buffers)
    context=dict(leaders=[leader(100,99)],pids=[99],sessions={9},receipt_paths=set(),after=H['utc'](stamp(0)),disposition=disposition)
    return H['later_history'](memory,history_ref,context,L,B['strict_json'])

def tests():
    result=evaluate(model(2))
    yes('two successful ordinary jobs retain every receipt and control',lambda:check([x['pid']for x in result[0]]==[100,1002,1012] and result[1]==[99,1000,1001,1010,1011] and result[3]==[2000,2001]))
    specs=model();specs[0]['receipts'].append({**specs[0]['receipts'][0],'leader':leader(1004,1003)});specs[0]['control'].append(1003)
    yes('multi-command jobs permit distinct explicitly covered parents',lambda:check(len(evaluate(specs)[0])==3))
    for name,mut,part in [
      ('omitted receipt parent',lambda s:s[0]['control'].remove(1001),'known control PID omitted'),
      ('unnamed receipt parent omitted',lambda s:s[0]['receipts'][0]['leader'].update(ppid=1003),'runner parent omitted'),
      ('single named runner disagrees with covered parent',lambda s:(s[0]['control'].append(1003),s[0]['receipts'][0]['leader'].update(ppid=1003)),'parent disagrees'),
      ('boolean receipt parent',lambda s:s[0]['receipts'][0]['leader'].update(ppid=True),'invalid integer'),
      ('zero receipt parent',lambda s:s[0]['receipts'][0]['leader'].update(ppid=0),'runner parent'),
      ('duplicate controls',lambda s:s[0]['control'].append(1001),'unique known control'),
      ('boolean controls',lambda s:s[0]['control'].append(True),'unique known control'),
      ('unsupported unnamed process field',lambda s:s[0]['start'].update(pid=1000),'unnamed control'),
      ('unsupported process identity field',lambda s:s[0]['start'].update(other_identity={'pid':1004}),'unsupported named process'),
      ('successful job falsely declares failure disposition',lambda s:s[0].update(preservation={'path':fpath('false'),'sha256':'a'*64}),'failure disposition'),
      ('receipt declares proof acceptance',lambda s:s[0]['receipts'][0].update(proof_acceptance=True),'widens acceptance'),
      ('successful outer hides failed receipt',lambda s:s[0]['receipts'][0].update(exit_code=1,status='command_failed'),'contains failed command'),
      ('receipt outside terminal interval',lambda s:s[0]['receipts'][0].update(finished_utc=stamp(5)),'receipt chronology'),
      ('zero commands',lambda s:s[0].update(receipts=[]),'receipt count'),
    ]:
        values=model();mut(values);no(name,lambda values=values:evaluate(values),part)
    values=model(2);values[1]['session']=values[0]['session'];no('duplicate later session',lambda:evaluate(values),'duplicate or recovered later session')
    values=model(2);values[1]['outcome']['started_utc']=stamp(4);no('overlapping jobs refuse',lambda:evaluate(values),'ordinary job order')
    values=model();values[0]['receipts'].append({**values[0]['receipts'][0],'leader':leader(1004,1003)});no('second command parent requires independent coverage',lambda:evaluate(values),'runner parent omitted')
    no('history exact complete controls',lambda:evaluate(mutate_history=lambda h:h['all_known_control_pids'].append(5000)),'complete exact known control union')
    no('history excludes unlisted earlier control',lambda:evaluate(mutate_history=lambda h:h['all_known_control_pids'].remove(99)),'complete exact known control union')
    no('history chronology follows last terminal',lambda:evaluate(mutate_history=lambda h:h.update(recorded_utc=stamp(4))),'history predates')
    no('history complete assertion literal',lambda:evaluate(mutate_history=lambda h:h.update(all_command_receipts_listed=1)),'complete later history assertions')
    no('history closed schema',lambda:evaluate(mutate_history=lambda h:h.update(extra=True)),'exact fields')
    data={fpath('lines'):b'a\rb\n\nlast'};pins={p:sha(v)for p,v in data.items()};memory=B['Memory'](pins,data);snapshot=B['RetainedSnapshot'](memory)
    p=next(iter(data));labels=snapshot.bind(p)
    yes('retained bind returns exact lexical pair',lambda:check(len(labels)==2 and all(str(v)==p for v in labels)))
    yes('retained false read returns hash string',lambda:check(snapshot.read(p,retain=False)==pins[p]))
    yes('retained true read returns exact bytes',lambda:check(snapshot.read(p)==data[p]))
    yes('snapshot lines follow LF only',lambda:check(list(snapshot.lines(p))==['a\rb\n','\n','last']))
    no('retained snapshot wrong expected hash',lambda:snapshot.read(p,'a'*64),'required input absent or conflicting')
    yes('guard byte bind retains bytes',lambda:check(memory.bind(p,pins[p])==data[p]))
    yes('guard nonretaining bind returns None',lambda:check(memory.bind(p,pins[p],retain=False)is None))
    many={fpath('empty-%s'%i):b'' for i in range(8192)};manypins={p:sha(v)for p,v in many.items()}
    capped=B['Memory'](manypins,many)
    yes('initial map exact8192 cap permitted',lambda:check(len(capped.pins)==8192))
    no('new history cannot create8193rd input',lambda:capped.add_history({'fictional':True}),'history exceeds')
    many[fpath('extra')]=b'';manypins[fpath('extra')]=sha(b'')
    no('initial map8193 rejects',lambda:B['Memory'](manypins,many),'complete finite supplied map')
    # Numeric headroom injection exercises add_history's own total-bound branch
    # without allocating a2GiB fictional fixture. It is not a Memory constructor test.
    near=B['Memory'](pins,data);near.total=2*2**30
    no('history addition observes total2GiB cap',lambda:near.add_history({'fictional':True}),'history exceeds')
    tree=ast.parse(SOURCES[str(SOURCE)]);defs={n.name:n for n in tree.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
    material=ast.unparse(defs['materialize']);prepare=ast.unparse(defs['prepare']);mem=ast.unparse(defs['Memory'])
    yes('full final V8 validate remains unconditional',lambda:check("result = checked['recovery']['validate'](RetainedSnapshot(memory), memory, gate, gate_ref, plan, base, previous, legacy, checked)"in material))
    yes('full recipe and predecessor functions remain mandatory',lambda:check("legacy['verify_recipe'](snapshot, base)"in prepare and "legacy['predecessors'](snapshot, base)"in prepare))
    yes('full auditor bundle and later history remain mandatory',lambda:check("h['bundle_checks'](inputs, binding['auditor_bundle'], checked, legacy, previous)"in prepare and "h['later_history'](memory, history_ref, context, legacy, checked['post']['strict_json'])"in prepare))
    yes('full leaf and total caps unchanged structurally',lambda:check('len(raw) <= 256 * 2 ** 20'in mem and 'self.total <= 2 * 2 ** 30'in mem))
    helper_text=SOURCES[str(HELPER)].decode()
    yes('full20 source-bound absence and raw validation precede13projection',lambda:check("'complete source-bound post-peer absence'"in helper_text and "guard['validate_absence'](full_absence,leaders,pids"in helper_text and "same(absence[key],full_absence[key])"in helper_text))
    yes('exact gate26 closure preserved',lambda:check(len(H['GATE_KEYS'])==26 and "exact(gate,GATE_KEYS,'root recovery one-shot gate')"in helper_text))

saved=[]
def denied(*args,**kwargs):raise AssertionError('forbidden I/O in fictional independent tests')
for obj,names in [(builtins,['open']),(io,['open']),(os,['open','stat','lstat','scandir','listdir','readlink','getenv','system','fork']),
                  (Path,['open','read_bytes','read_text','write_bytes','write_text','resolve','stat','lstat','iterdir','mkdir']),
                  (subprocess,['Popen','run','call','check_output','check_call']),(socket,['socket','create_connection'])]:
    for name in names:
        if hasattr(obj,name):saved.append((obj,name,getattr(obj,name)));setattr(obj,name,denied)
try:tests()
finally:
    for obj,name,value in reversed(saved):setattr(obj,name,value)
print(json.dumps({'schema':'persistent_string_promotion_boundary_builder_independent_history_caps_checks_v1',
                 'all_passed':True,'check_count':len(CASES),'checks':CASES,'source_pins':PINS,
                 'production_predicate_spies_used':False,'source_only':True,'actual_boundary_validated':False,
                 'operational_paths_read':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
