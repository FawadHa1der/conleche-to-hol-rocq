"""Root collection of generation3's exact compiler failure; no proof commands."""
import datetime,hashlib,json,runpy
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v3')
O=C/'evidence/persistent-string-promotion-actual-launch-v3';D=C/'evidence/persistent-string-promotion-failure-v3-terminal-metadata'
checks={}
def require(x,m):
    if not x:raise RuntimeError(m)
def bind(p,h=None):
    p=Path(p);before=p.stat();raw=p.read_bytes();got=hashlib.sha256(raw).hexdigest();require(h is None or h==got,'hash '+str(p));after=p.stat();require(all(getattr(before,'st_'+k)==getattr(after,'st_'+k)for k in ('dev','ino','mode','nlink','uid','gid','size','mtime_ns','ctime_ns')),'changed '+str(p));checks[str(p)]=got;return raw
def read(p,h=None):return json.loads(bind(p,h))
def save(p,d):
    with p.open('x')as f:json.dump(d,f,indent=2,sort_keys=True);f.write('\n')
collection=read(O/'outer-session-collection.json');outcome=read(O/'outer-outcome.json');start=read(O/'launch-start.json')
require(collection['session_id']==27377 and type(collection['tool_result']['exit_code'])is int and collection['tool_result']['exit_code']==1,'exact collected failure')
require(json.loads(collection['tool_result']['output'])==outcome and outcome['outer_exit_code']==1,'outcome')
result=read(B/'partial-extension-result.json','45ba90d911710defa0b8ade80f61721e1361e2b9a7d93c0e61e5e56465d6a791')
require(result['status']=='not_passed'and len(result['commands'])==40 and result['commands'][-1]['label']=='compile_AguaLArenaTypedNamePersistentOps'and all(x['label']!='recursive_kernel'for x in result['commands']),'exact failed phase')
rows=[];receipts=[]
for i,entry in enumerate(result['commands']):
    p=Path(entry['receipt']);d=read(p,entry['receipt_sha256']);require(d['exit_code']==(0 if i<39 else 1),'receipt exit');rows.append({'receipt':str(p),'receipt_sha256':entry['receipt_sha256'],'leader':d['leader']});receipts.append(d)
failed=result['commands'][-1];fp=Path(failed['receipt']);log=bind(fp.with_name('command.log'),'55794356a44a76817a627f58ec1e8a730a5693b3035d2b783dd33a9cc81dbeb1')
require(b'line 60' in log and b'Found no subterm matching' in log,'exact compiler refusal')
source=C.parent.parent/'rocq/AguaLArenaTypedNamePersistentOps.v';bind(source,'805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9');bind(B/source.name,checks[str(source)])
old=read(C/'evidence/native-conagua-failure-preservation-actual-launch-v4/post-terminal-group-absence.json','3148314ad131da8ec5ae0b353f69bd8d0507c93da5225110f23ea3df6f44897d')
require(not any(old[k]for k in ('members','errors','disappeared')),'prior absence')
parser=C/'evidence/launch-hol-remaining100-actual-v5.py';bind(parser,'0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7');ns=runpy.run_path(str(parser),run_name='root_terminal_only')
all_leaders=old['leaders']+[x['leader']for x in rows]
try:scan=ns['scan_groups'](all_leaders)
except ns['GroupScanRefusal']as e:save(O/'post-terminal-scan-refusal.json',e.report);raise
require(start['launcher_pid']not in [x['pid']for x in scan['observations']],'launcher absent')
scan.update(schema='persistent_string_promotion_generation3_all_serial_groups_absence_v1',leaders=all_leaders,launcher_pid=start['launcher_pid'],launcher_pid_absent=True,proof_acceptance=False,full_port_complete=False)
save(O/'post-terminal-all-serial-groups-absence.json',scan)
generation={**scan,'schema':'persistent_string_promotion_generation3_failed_group_absence_v1','groups':sorted(x['leader']['pgrp']for x in rows),'leaders':rows,'result':{'path':str(B/'partial-extension-result.json'),'sha256':checks[str(B/'partial-extension-result.json')]}}
save(O/'failed-all-groups-absence.json',generation)
D.mkdir();(D/'generation').mkdir();manifest={}
paths=[B/'request.json',B/'partial-extension-result.json']+[Path(x['receipt'])for x in result['commands']]+[fp.parent/n for n in receipts[-1]['evidence_files']]
for p in paths:
    raw=bind(p);dest=D/'generation'/p.relative_to(B);dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open('xb')as f:f.write(raw)
    manifest[str(dest)]={'source':str(p),'sha256':checks[str(p)],'bytes':len(raw)}
with (D/'source-before.v').open('xb')as f:f.write(bind(source))
manifest[str(D/'source-before.v')]={'source':str(source),'sha256':checks[str(source)],'bytes':source.stat().st_size}
with (D/'outer.log').open('xb')as f:f.write(bind(outcome['outer_log'],'f3f69721885d41c421b816d9760a2361ec86b99affc52063d0edd4659e6aa907'))
manifest[str(D/'outer.log')]={'source':outcome['outer_log'],'sha256':checks[outcome['outer_log']],'bytes':Path(outcome['outer_log']).stat().st_size}
save(D/'manifest.json',{'schema':'persistent_string_promotion_generation3_terminal_snapshots_v1','files':manifest,'proof_acceptance':False,'full_port_complete':False})
record={'schema':'persistent_string_promotion_generation3_root_failure_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'session_id':27377,'outer_exit_code':1,'checked_files':checks,'commands':40,'successful_markers':614,'original_reuse':577,'fresh_compiles':37,'failed_module':'AguaLArenaTypedNamePersistentOps','failure_line':60,'failure':'No syntactic subterm matching nAtNew(...nFreshHandle...) for rewrite in n_persistent_append_new_view','previous_explicit_argument_repair_passed_this_compilation':True,'kernel_started':False,'failed_receipt':failed,'source_before_sha256':checks[str(source)],'whole_generation_preserved_yet':False,'original_generation_unchanged':True,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
save(O/'root-failure-observation.json',record)
print(json.dumps({'record_sha256':hashlib.sha256((O/'root-failure-observation.json').read_bytes()).hexdigest(),'all_groups':len(scan['groups']),'generation_groups':len(rows),'raw_rows':len(scan['observations']),'snapshots':len(manifest)}))
