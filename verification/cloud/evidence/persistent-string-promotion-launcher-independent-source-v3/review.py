"""Independent source/retained-metadata review; never executes launcher top-level."""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import builtins
import os
import subprocess
import socket
import fcntl

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
E = C / 'evidence/persistent-string-promotion-launcher-independent-source-v3'
P = C / 'evidence/launch-persistent-string-promotion-actual-v3.py'
OLD = C / 'evidence/launch-persistent-string-promotion-actual-v2.py'
retained = {}
def read(p, expected=None):
    p = Path(p)
    if not p.is_relative_to(ROOT):
        raise RuntimeError('nonrepository input forbidden')
    raw = p.read_bytes()
    h = hashlib.sha256(raw).hexdigest()
    if expected is not None and h != expected:
        raise RuntimeError('source/control digest changed: ' + str(p))
    retained[str(p)] = h
    return raw

def load(p, expected=None):
    return json.loads(read(p, expected))

source = read(P, 'c2685a10e56da3857f248e5a43ef49d0a60fc2800a558c38e484dd3bba6fb2d1').decode()
old = read(OLD, '0e17ded34162255056f17626e54cb6e9681f7cc46c9f3861bfb20cd6508b8bcc').decode()
candidate = load(C/'persistent-string-promotion-launcher-candidate-v3.json', 'c58be99d06d21503058124149db9670e645d8a6099b1c2b38dc50a54bb9c7a1b')
freeze = load(C/'evidence/persistent-string-promotion-launcher-source-review-v3/source-freeze.json', '45408890244b96e959eb77fdae73bd395b0d7b2dd36e042901dd7a4643cf0091')
for p,h in freeze['source_files'].items(): read(C/p,h)
contract = load(C/'persistent-string-promotion-root-launch-plan-v1.json', '0c8f25805c19558ac873ee9de709cdd7a3d2b8e66b01dd29483f1a6f9f79efdd')
load(C/'persistent-string-promotion-root-launch-review-v1.json',contract['root_launch_review_sha256'])
load(C/'persistent-string-promotion-root-launcher-selection-v2.json','def4e09bc41b60903dab611674d48dba2832f5d58e6fe7faa242a6d8e1bd0994')
assert candidate['proof_command_argv'] == contract['command_argv']
assert candidate['expected_request_sha256'] == contract['expected_request_sha256'] == hashlib.sha256((json.dumps(contract['expected_request'],indent=2,sort_keys=True)+'\n').encode()).hexdigest()
assert candidate['source_modules']==694 and candidate['expected_reuse']==577 and candidate['expected_fresh']==117
assert candidate['unchanged_scheduling_policy']=={'compile_rss_bytes':4*1024**3,'compile_seconds':300,'kernel_rss_bytes':4*1024**3,'kernel_seconds':3600,'minimum_disk_free_bytes':4*1024**3,'minimum_headroom_bytes':11*1024**3,'reserve_bytes':7*1024**3}
assert old[old.index('launch = BASE'):old.index('# The prior actual process')] == source[source.index('launch = BASE'):source.index('# This exact failed native phase')]
oldtail=old[old.index("leader = receipt['leader']\nscan ="):]
newtail=source[source.index("leader = receipt['leader']\nscan ="):]
newtail=newtail.replace("# Retain the exact failure controls through the live scheduling observations.\nfor path, digest in native_pins.items():\n    check(path, digest)\n",'').replace("    'native_failure_scheduling_gate': native_terminal, 'native_failure_control_sha256': native_pins,\n",'')
assert oldtail==newtail
# Author harness is independently rerun up to its final output-only statements.
# Its reads are repository sources and saved diagnostic snapshots; no launcher import.
author_path=C/'evidence/persistent-string-promotion-launcher-source-review-v3/test-pure-gate-v1.py'
author=ast.parse(read(author_path).decode())
cut=next(i for i,n in enumerate(author.body) if isinstance(n,ast.With))
ns={'__file__':str(author_path)}
exec(compile(ast.Module(body=author.body[:cut],type_ignores=[]),str(author_path),'exec'),ns)
assert len(ns['cases'])==25 and all(row['rejected'] for row in ns['cases'])
args=ns['args']; gate=ns['gate']; pins=candidate['native_failure_control_sha256']
diag=args[6]
# Every live-path pin is checked against the exact retained diagnostic copy.
by_original={v['original_path']:(ROOT/p,v) for p,v in diag['snapshots'].items()}
for p,h in pins.items():
    if Path(p).is_relative_to(ROOT): read(p,h)
    else:
        snapshot,row=by_original[p]
        assert not row['gzip'] and row['original_sha256']==h
        read(snapshot,h)
for p in [C/'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json', C/'evidence/native-conagua-default-actual-launch-v1/outer-outcome.json', C/'evidence/native-conagua-default-actual-launch-v1/post-terminal-group-absence.json',C/'evidence/native-conagua-default-failure-v1/root-failure-observation.json']:
    read(p,pins[str(p)])
collection,terminal,receipt,initial,phase,absence,diagnosis=args
assert collection['tool']=='write_stdin' and collection['arguments']['session_id']==2970
assert set(receipt['leader'])=={'pid','state','ppid','pgrp','start_ticks','rss_bytes'}
assert receipt['leader']==absence['leader']
assert len({r['pid'] for r in absence['observations']})==165
for row in absence['observations']:
    raw=row['raw_stat']; fields=raw[raw.rindex(')')+2:].split()
    assert int(raw.split(' ',1)[0])==row['pid'] and fields[0]==row['state'] and int(fields[2])==row['pgrp'] and int(fields[19])==row['start_ticks']
assert all(datetime.datetime.fromisoformat(t.replace('Z','+00:00')).utcoffset()==datetime.timedelta(0) for t in [phase['finished_utc'],receipt['finished_utc'],terminal['finished_utc'],collection['recorded_utc'],absence['started_utc'],absence['finished_utc']])

extra=[]
def rejected(label, fn):
    try: fn()
    except (AssertionError,KeyError,ValueError,TypeError,RuntimeError): extra.append({'case':label,'rejected':True}); return
    raise RuntimeError('unexpected accepted synthetic case: '+label)
def attack(label,index,path,value):
    data=copy.deepcopy(args);target=data[index]
    for k in path[:-1]:target=target[k]
    target[path[-1]]=value
    rejected(label,lambda:gate(*data))
def noio(*a,**kw):raise RuntimeError('I/O forbidden in pure extracted-node tests')
# Only extracted predicate/guard/resource/freshness AST executes under I/O prohibitions.
with patch.object(builtins,'open',noio),patch.object(Path,'open',noio),patch.object(Path,'read_bytes',noio),patch.object(Path,'read_text',noio),patch.object(os,'open',noio),patch.object(os,'system',noio),patch.object(subprocess,'Popen',noio),patch.object(socket,'socket',noio),patch.object(fcntl,'flock',noio):
    assert gate(*copy.deepcopy(args))['failure_not_accepted'] is True
    for row in [('terminal-bool-exit',1,['outer_exit_code'],True),('phase-bool-schema',4,['schema'],True),('receipt-output-map',2,['outputs'],{}),('receipt-emergency-stop',2,['emergency_stop'],True),('initial-started',3,['status'],'running'),('initial-exit',3,['exit_code'],0),('initial-failure',3,['failure'],'failure'),('receipt-cwd-mismatch',2,['cwd'],'/fictional'),('phase-third-command',4,['commands'],phase['commands']+[phase['commands'][0]]),('diagnosis-successful-audit',6,['successful_native_audit_run'],True),('absence-disappeared',5,['disappeared'],[999]),('absence-leader-mismatch',5,['leader','start_ticks'],1),('collection-naive-time',0,['recorded_utc'],'2026-12-04T08:33:22'),('initial-proof-integer-zero',3,['proof_acceptance'],0),('diagnosis-full-port-true',6,['full_port_complete'],True)]:attack(*row)
    tree=ast.parse(source)
    guard=next(n for n in tree.body if isinstance(n,ast.If))
    assert guard.lineno < min(n.lineno for n in ast.walk(tree) if isinstance(n,ast.Assert))
    for optimize,envval in [(1,None),(2,None),(0,'1'),(0,'0'),(0,'2')]:
        namespace={'sys':SimpleNamespace(flags=SimpleNamespace(optimize=optimize)),'os':SimpleNamespace(environ={}if envval is None else {'PYTHONOPTIMIZE':envval})}
        code=compile(ast.Module(body=[guard],type_ignores=[]),'synthetic-optimization-guard','exec',optimize=optimize)
        rejected('optimization-'+str(optimize)+'-'+str(envval),lambda c=code,n=namespace:exec(c,n))
    resource=next(n for n in tree.body if isinstance(n,ast.Assert) and 'headroom' in ast.unparse(n))
    code=compile(ast.Module(body=[resource],type_ignores=[]),'synthetic-resource-guard','exec')
    exec(code,{'headroom':11*1024**3,'disk_free':4*1024**3})
    for h,d in [(11*1024**3-1,4*1024**3),(11*1024**3,4*1024**3-1)]:rejected('resource-underflow-'+str(h)+'-'+str(d),lambda h=h,d=d:exec(code,{'headroom':h,'disk_free':d}))
    group=next(n for n in tree.body if isinstance(n,ast.Assert) and ast.unparse(n)=='assert not scan[\'members\'] and (not scan[\'errors\'])')
    code=compile(ast.Module(body=[group],type_ignores=[]),'synthetic-group-guard','exec')
    exec(code,{'scan':{'members':[],'errors':[]}})
    for name in ('members','errors'):rejected('live-'+name,lambda name=name:exec(code,{'scan':{'members':[{}]if name=='members'else[],'errors':[{}]if name=='errors'else[]}}))
    fresh=next(n for n in tree.body if isinstance(n,ast.For) and ast.unparse(n.iter)=='(build, log, OUT)')
    code=compile(ast.Module(body=[fresh],type_ignores=[]),'synthetic-freshness-guard','exec')
    class Fake:
        def __init__(self,exists=False,symlink=False):self.e=exists;self.s=symlink
        def exists(self):return self.e
        def is_symlink(self):return self.s
    exec(code,{k:Fake() for k in ('build','log','OUT')})
    for key in ('build','log','OUT'):
        for kind in ('exists','symlink'):
            env={k:Fake() for k in ('build','log','OUT')};env[key]=Fake(**{kind:True})
            rejected('fresh-'+key+'-'+kind,lambda env=env:exec(code,env))

for p,h in retained.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h,p
result={'schema':'promotion694_v3_independent_source_checks_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'author_positive_cases_independently_rerun':1,'author_negative_cases_independently_rerun':25,'additional_negative_cases':extra,'additional_negative_count':len(extra),'additional_positive_cases':4,'known_terminal_pin_bytes_verified_from_repository_copies':10,'recorded_raw_stat_rows_checked':165,'all_retained_repository_inputs_unchanged':True,'retained_repository_inputs':retained,'unchanged_694_recipe_and_live_guard_tail':True,'actual_launcher_preflight_or_proof_executed':False,'native_build_prefix_proc_or_object_reads':False,'proof_lock_acquired':False,'proof_acceptance':False,'full_port_complete':False}
with (E/'checks.json').open('x') as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'source_review_checks':'passed','author_cases':26,'additional_negative_cases':len(extra),'retained_inputs':len(retained)}))
