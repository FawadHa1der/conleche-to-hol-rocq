"""Independent source review: frozen repository inputs and fictional fixtures."""
import ast
import copy
import hashlib
import json
import os
from pathlib import Path
import sys

C=Path(__file__).resolve().parents[2]
OUT=Path(__file__).resolve().parent
AUTHOR=C/'evidence/persistent-string-promotion-launcher-source-review-v5'
blocked=[]
def deny(event,args):
    if event in ('subprocess.Popen','os.system','os.fork','os.posix_spawn'):
        blocked.append(event);raise AssertionError('process invocation forbidden')
    if event in ('open','os.scandir','os.listdir')and args and isinstance(args[0],(str,bytes,os.PathLike)):
        p=os.path.abspath(os.fsdecode(args[0]))
        if any(p==q or p.startswith(q+'/')for q in ('/workspace/.proof-native','/workspace/.proof-linux','/proc')):
            blocked.append(p);raise AssertionError('actual evidence path forbidden')
sys.addaudithook(deny);sys.dont_write_bytecode=True
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def write(p,v):
    with p.open('x')as f:json.dump(v,f,indent=2,sort_keys=True);f.write('\n')
assert sha(AUTHOR/'source-freeze.json')=='01e72e5d8fdec1acaa151a94327ecd4f5d99eaf9d50f8e89a4946a16aeea1623'
assert sha(AUTHOR/'manifest.json')=='b39b941bf189957fed3907620641fbdd6e1865a41fd825a62d438944a8ebf18c'
frozen=read(AUTHOR/'source-freeze.json');manifest=read(AUTHOR/'manifest.json')
pins={p:r['sha256']for p,r in manifest['files'].items()}
pins.update(frozen['preparation_repository_inputs']);pins.update(frozen['unchanged_old_controls'])
for p,h in pins.items():assert Path(p).is_relative_to(C)and sha(Path(p))==h,p
# Execute only the reviewed author harness. Suppress its final output writer;
# predicate extraction already excludes main/preflight/producer imports.
harness=AUTHOR/'test-gates-v1.py';tree=ast.parse(harness.read_text())
assert isinstance(tree.body[-2],ast.With)and isinstance(tree.body[-1],ast.Expr)
ns={'__file__':str(harness),'__name__':'independent_pure_review'}
exec(compile(ast.Module(body=tree.body[:-2],type_ignores=[]),str(harness),'exec'),ns)
assert ns['record']['positive_count']==9 and ns['record']['negative_count']==306
cases=[]
def reject(label,fn):
    try:fn()
    except (ValueError,KeyError,TypeError,FileNotFoundError):cases.append({'case':label,'rejected':True});return
    cases.append({'case':label,'rejected':False})
def accept(label,fn):fn();cases.append({'case':label,'accepted':True})
gatecall=ns['gatecall'];records=ns['records'];gp=ns['gatepath'];ap=ns['absencepath'];cp=ns['collectionpath'];op=ns['outcomepath'];rp=ns['receiptpath']
def change(path,keys,value):
    d=copy.deepcopy(records);target=d[path]
    for k in keys[:-1]:target=target[k]
    target[keys[-1]]=value;return d
for flag in ('one_shot','serial_slot_assigned','all_intervening_jobs_listed'):
    reject('root-flag-integer-'+flag,lambda flag=flag:gatecall(change(gp,[flag],1)))
for key in ('proof_acceptance','full_port_complete'):
    reject('root-false-integer-'+key,lambda key=key:gatecall(change(gp,[key],0)))
for label,path,keys,value in [
 ('outcome-schema-number',op,['schema'],1),('noncanonical-sha',gp,['fresh_root_absence','sha256'],'A'*64),
 ('later-launcher-bool',gp,['intervening_jobs',0,'launcher_pid'],True),
 ('receipt-schema-float',rp,['schema'],1.0),('receipt-exit-bool',rp,['exit_code'],False),
 ('leader-ppid-negative',rp,['leader','ppid'],-1),('leader-state-unknown',rp,['leader','state'],'?'),
 ('absence-leading-pid-zero',ap,['observations',0,'pid'],0),
 ('absence-extra-row-field',ap,['observations',0,'extra'],1),
 ('root-extra-field',gp,['unexpected'],False),
 ('late-snapshot-group-drop',ap,['groups'],[]),
 ('later-collection-nonfinite-duration',cp,['tool_result','wall_time_seconds'],float('inf')),
]:reject(label,lambda path=path,keys=keys,value=value:gatecall(change(path,keys,value)))
d=copy.deepcopy(records);d[gp]['intervening_jobs'][0]['receipt_refs']*=2
reject('duplicate-later-receipt-leader',lambda:gatecall(d))
d=copy.deepcopy(records);d[ap]['observations']*=2
reject('duplicate-root-observed-pid',lambda:gatecall(d))
# A coherent extra later terminal must also be included, including its group.
d=copy.deepcopy(records);job=copy.deepcopy(d[gp]['intervening_jobs'][0]);job['session_id']=53315
cp2=cp+'-later';op2=op+'-later';rp2=rp+'-later'
job['collection']['path']=cp2;job['outcome']['path']=op2;job['receipt_refs'][0]['path']=rp2;job['launcher_pid']=900003
d[cp2]=copy.deepcopy(d[cp]);d[op2]=copy.deepcopy(d[op]);d[rp2]=copy.deepcopy(d[rp])
d[cp2]['session_id']=d[cp2]['arguments']['session_id']=53315
d[op2].update(started_utc='2026-12-04T11:01:03Z',finished_utc='2026-12-04T11:01:30Z')
d[cp2]['recorded_utc']='2026-12-04T11:01:31Z';d[cp2]['tool_result']['output']=json.dumps(d[op2])
d[rp2].update(started_utc='2026-12-04T11:01:04Z',finished_utc='2026-12-04T11:01:29Z')
d[rp2]['leader']['pid']=d[rp2]['leader']['pgrp']=900002
d[gp]['intervening_jobs'].append(job);d[ap]['leaders'].append(d[rp2]['leader']);d[ap]['groups']=sorted(x['pgrp']for x in d[ap]['leaders'])
accept('coherent-additional-later-session83groups',lambda:gatecall(d))
d2=copy.deepcopy(d);d2[ap]['leaders'].pop();d2[ap]['groups'].remove(900002)
reject('additional-later-session-group-omitted',lambda:gatecall(d2))
d2=copy.deepcopy(d);d2[gp]['intervening_jobs'].reverse()
reject('later-jobs-reversed-chronology',lambda:gatecall(d2))
# No live path: exercise strict Snapshot alias behavior over peer-owned files.
sys.path.insert(0,str(C))
from hol_remaining100_snapshot_v2 import Snapshot
fixture=OUT/'FICTIONAL-PATHS';fixture.mkdir()
target=fixture/'fictional.json';target.write_text('{"fixture_only":true}\n')
link=fixture/'alias.json';link.symlink_to(target.name)
s=Snapshot();assert s.json(link,sha(target))=={'fixture_only':True};s.finish()
facts={'snapshot_allows_file_alias_with_exact_digest':True,
 'root_gate_checks_only_lexical_evidence_containment':True,
 'descriptor_checks_absolute_path_only':True,
 'parent_traversal_refused_by_real_snapshot':False}
try:Snapshot().json(fixture/'..'/'FICTIONAL-PATHS'/'fictional.json',sha(target))
except ValueError:facts['parent_traversal_refused_by_real_snapshot']=True
assert facts['parent_traversal_refused_by_real_snapshot']
# Semantic gate-path tests use only FakeSnapshot, never touch their paths.
external='/FICTIONAL-OUTSIDE-REPOSITORY/collection.json';d=copy.deepcopy(records);d[external]=d.pop(cp);d[gp]['intervening_jobs'][0]['collection']['path']=external
try:gatecall(d);facts['external_later_collection_descriptor_accepted_in_fake_gate']=True
except (ValueError,KeyError,TypeError):facts['external_later_collection_descriptor_accepted_in_fake_gate']=False
for p,h in pins.items():assert sha(Path(p))==h,p
assert not blocked
write(OUT/'pure-review-results.json',{'schema':'independent_outer_v5_source_review_pure_results',
 'author_tests':{'positive':9,'negative':306},'independent_cases':cases,
 'path_boundary_facts':facts,'before_after_pins':pins,'all_pins_unchanged':True,
 'blocked_actual_access_attempts':blocked,'actual_launcher_or_preflight':False,
 'actual_gate_created':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'pins':len(pins),'author_positive':9,'author_negative':306,
 'independent_cases':len(cases),'counterexamples':[x for x in cases if x.get('rejected')is False],
 'path_boundary_facts':facts},sort_keys=True))
