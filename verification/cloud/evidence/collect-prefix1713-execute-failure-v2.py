"""Collect actual dependency-order refusal without rerunning any proof command."""
import datetime, hashlib, json, os, runpy
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/failed-main-prefix1713-execute-actual-v2'
B=Path('/workspace/.proof-native/worker-count-decision-prefix1713-v2')
checks={}
def require(x,m):
    if not x: raise RuntimeError(m)
def bind(p,h=None):
    p=Path(p); require(p.resolve(strict=True)==p,'canonical input')
    data=p.read_bytes(); got=hashlib.sha256(data).hexdigest()
    require(h is None or h==got,'changed '+str(p)); checks[str(p)]=got; return data
def read(p,h=None): return json.loads(bind(p,h))
def save(n,d):
    with (OUT/n).open('x') as f: json.dump(d,f,indent=2,sort_keys=True); f.write('\n')
collection=read(OUT/'tool-terminal-collection.json'); outcome=read(OUT/'outer-outcome.json')
require(collection['session_id']==53314 and type(collection['retained_result']['exit_code'])is int and collection['retained_result']['exit_code']==1,'collected failure')
require(json.loads(collection['retained_result']['output'])==outcome and outcome['outer_exit_code']==1,'outcome')
start=read(OUT/'launch-start.json')
result=read(B/'failed-main-prefix-result.json')
require(result['status']=='not_passed' and len(result['commands'])==1 and result['commands'][0]['label']=='coqdep_sort','exact failed phase')
require('new sorted subset differs from exact reconstructed record' in result['exception'],'exact failure')
entry=result['commands'][0]; receipt=read(entry['receipt'],entry['receipt_sha256'])
require(receipt['exit_code']==0 and receipt['status']=='command_passed_not_proof_accepted' and receipt['failure']is None,'dependency command itself passed')
require(receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','runner')
attempt=Path(entry['receipt']).parent
require(set(p.name for p in attempt.iterdir())==set(receipt['evidence_files'])|{'receipt.json'},'complete attempt membership')
raw=OUT/'raw-coqdep-sort-attempt'; raw.mkdir()
for n,h in receipt['evidence_files'].items():
    data=bind(attempt/n,h)
    with (raw/n).open('xb')as f:f.write(data)
with (raw/'receipt.json').open('xb')as f:f.write(bind(entry['receipt'],entry['receipt_sha256']))
for src,dst in [(B/'failed-main-prefix-result.json','failed-main-prefix-result.json'),(Path(outcome['outer_log']),'failed-outer.log')]:
    with (OUT/dst).open('xb')as f:f.write(bind(src))
old=read(C/'evidence/failed-main-prefix1713-preparation-audit-launch-v2/post-terminal-group-absence.json')
require(not any(old[k]for k in ('members','errors','disappeared')),'prior groups absent')
parser=C/'evidence/launch-hol-remaining100-actual-v5.py'
bind(parser,'0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns=runpy.run_path(str(parser),run_name='root_collection_only')
for row in old['observations']:
    p=ns['parse_proc_stat'](str(row['pid']),row['raw_stat'])
    require(all(p[k]==row[k]for k in ('pid','pgrp','start_ticks','state')),'historical raw row')
leaders=old['leaders']+[receipt['leader']]
try: scan=ns['scan_groups'](leaders)
except ns['GroupScanRefusal']as e: save('post-terminal-scan-refusal.json',e.report); raise
require(start['launcher_pid']not in [p['pid']for p in scan['observations']],'launcher absent')
scan.update(schema='prefix1713_execute_failure_terminal_absence_v2',leaders=leaders,launcher_pid=start['launcher_pid'],launcher_pid_absent=True,proof_acceptance=False,usable_as_origin=False,full_port_complete=False)
save('post-terminal-group-absence.json',scan)
obs={'schema':'prefix1713_execute_root_failure_observation_v2','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checks,'session_id':53314,'outer_exit_code':1,'result_sha256':checks[str(B/'failed-main-prefix-result.json')],'receipt':entry['receipt'],'receipt_sha256':entry['receipt_sha256'],'actual_commands_started':1,'actual_command_labels':['coqdep_sort'],'coqdep_exit_code':0,'kernel_started':False,'adjacency_started':False,'failure':'Exact parsed sorted order differed from retained prefix plan; detailed cause under independent diagnosis.','elapsed_seconds':receipt['elapsed_seconds'],'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':receipt['minimum_headroom_bytes'],'generation_preserved_in_place':True,'whole_generation_archive_created':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
save('root-failure-observation.json',obs)
print(json.dumps({'record_sha256':hashlib.sha256((OUT/'root-failure-observation.json').read_bytes()).hexdigest(),'groups':len(scan['groups']),'raw_rows':len(scan['observations']),'receipt_leader':receipt['leader'],'result_sha256':obs['result_sha256']}))
