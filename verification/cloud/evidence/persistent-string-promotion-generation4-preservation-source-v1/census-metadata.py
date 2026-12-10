"""Bounded retained failure metadata census. No live scan, payload hash or archive."""
import collections,hashlib,json,os,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
B=Path('/workspace/.proof-native/linux-persistent-string-promotion-v4');O=E/'persistent-string-promotion-actual-launch-v4'
H=E/'persistent-string-promotion-generation4-preservation-source-v1'
COL=E/'persistent-string-promotion-gate-materialization-root-launch-v1/guard-tool-terminal-collection.json'
LOG=Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v4.log')
observed={}
def read(path):
 raw=path.read_bytes();assert len(raw)<=16*2**20;h=hashlib.sha256(raw).hexdigest();observed[str(path)]={'sha256':h,'bytes':len(raw)};return json.loads(raw)
def census(root):
 totals={'files':0,'directories':1,'bytes':0,'other':0};groups={};count=0
 for current,dirs,files in os.walk(root,followlinks=False):
  for name in dirs+files:
   p=Path(current)/name;s=p.lstat();rel=p.relative_to(root)
   group=rel.parts[0] if len(rel.parts)>1 else '<root-directories>' if stat.S_ISDIR(s.st_mode) else '<root-files>'
   g=groups.setdefault(group,{'files':0,'directories':0,'bytes':0,'other':0})
   kind='files' if stat.S_ISREG(s.st_mode) else 'directories' if stat.S_ISDIR(s.st_mode) else 'other'
   totals[kind]+=1;g[kind]+=1
   if kind=='files':totals['bytes']+=s.st_size;g['bytes']+=s.st_size
   count+=1;assert count<=1000000
 return {'root':str(root),'totals':totals,'compact_groups':groups}
partial=read(B/'partial-extension-result.json');request=read(B/'request.json');outcome=read(O/'outer-outcome.json');start=read(O/'launch-start.json');preflight=read(O/'preflight.json');collection=read(COL)
assert partial['status']=='not_passed' and outcome['outer_exit_code']==outcome['producer_exit_code']==1
assert collection['session_id']==35992 and len(collection['collections'])==3
assert collection['start']['tool_result']['chunk_id']=='ba9796' and collection['start']['tool_result']['output']==''
assert [x['tool_result']['chunk_id'] for x in collection['collections']]==['5395b5','1e266d','f50154']
assert collection['collections'][-1]['tool_result']['exit_code']==1
joined=collection['start']['tool_result']['output']+''.join(x['tool_result']['output'] for x in collection['collections'])
assert json.loads(joined)==outcome
receipts=[];leaders=[];parents=set();status=collections.Counter();inputs={};evidence_count=0
for item in partial['commands']:
 path=Path(item['receipt']);assert path.parent.parent==B/'evidence' and path.name=='receipt.json'
 receipt=read(path);assert observed[str(path)]['sha256']==item['receipt_sha256']
 leader=receipt['leader'];assert set(leader)=={'pid','ppid','pgrp','start_ticks','state','rss_bytes'}
 assert all(type(leader[k]) is int and leader[k]>0 for k in ('pid','ppid','pgrp','start_ticks')) and leader['pid']==leader['pgrp']
 leaders.append(leader);parents.add(leader['ppid']);status[receipt['status']]+=1;evidence_count+=len(receipt['evidence_files'])
 for p,h in receipt['inputs'].items():
  assert p not in inputs or inputs[p]==h;inputs[p]=h
 receipts.append({'label':item['label'],'path':str(path),'sha256':item['receipt_sha256'],'leader':leader,'status':receipt['status'],'exit_code':receipt['exit_code']})
assert len(receipts)==113 and len(parents)==1 and receipts[-1]['label']=='compile_AguaLArenaPoolCopy0Loop' and receipts[-1]['exit_code']==1
assert status=={'command_passed_not_proof_accepted':112,'command_failed':1}
assert len({x['pid'] for x in leaders})==len(leaders)
base=preflight['root_scheduling_gate'];union={x['pid']:x for x in base['leaders']}
assert len(union)==len(base['leaders'])==236
for leader in leaders:
 assert leader['pid'] not in union or union[leader['pid']]==leader;union[leader['pid']]=leader
rows={x['pid']:x for x in preflight['prior_group_scan']['observations']}
launcher=rows[start['launcher_pid']];fields=launcher['raw_stat'][launcher['raw_stat'].rfind(')')+2:].split()
assert int(fields[1])==launcher['ppid'] and int(fields[2])==launcher['pgrp'] and int(fields[19])==launcher['start_ticks']
direct_parent=rows[launcher['ppid']]
new_controls=parents|{start['launcher_pid'],direct_parent['pid']}
controls=sorted(set(base['required_absent_pids'])|new_controls)
ancestry=[];pid=start['launcher_pid'];seen=set()
while pid in rows and pid not in seen:
 seen.add(pid);row=rows[pid];ancestry.append(row);pid=row['ppid']
markers=collections.Counter()
for path in sorted((B/'compiled').iterdir()):
 assert path.is_file() and path.suffix=='.json';v=read(path);markers[v['kind']]+=1
assert markers=={'compiled':110,'reused_partial_certificate':577}
source=R/'rocq/AguaLArenaPoolCopy0Loop.v';raw=source.read_bytes();source_sha=hashlib.sha256(raw).hexdigest()
assert source_sha=='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f' and inputs[str(B/source.name)]==source_sha
observed[str(source)]={'sha256':source_sha,'bytes':len(raw)}
raw=LOG.read_bytes();assert len(raw)<=16*2**20;observed[str(LOG)]={'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
report={'schema':'persistent_string_promotion_generation4_retained_metadata_census_v1',
 'build_census':census(B),'outer_census':census(O),'observed_metadata':observed,
 'commands':receipts,'command_status_counts':dict(status),'declared_command_evidence_file_count':evidence_count,
 'declared_input_refs':inputs,'external_declared_input_count':sum(not Path(p).is_relative_to(B) for p in inputs),
 'markers':dict(markers),'actual_outer_session':35992,'actual_outer_exit_code':1,
 'terminal_collection':{'path':str(COL),**observed[str(COL)]},'gate_ref':{'path':start['root_gate_path'],'sha256':start['root_gate_sha256']},
 'prior_leaders':base['leaders'],'prior_controls':base['required_absent_pids'],'new_leaders':leaders,'new_control_pids':sorted(new_controls),
 'launcher_observed_ancestry':ancestry,'additional_sandbox_ancestor_controls_require_root_scope_decision':True,
 'derived_leaders':[union[k] for k in sorted(union)],'derived_controls':controls,
 'leader_count':len(union),'control_count':len(controls),'fresh_absence_observed':False,'live_process_scan_performed':False,
 'compiled_object_or_archive_bytes_read':False,'whole_build_payload_inventory_hashed':False,'source_and_outer_log_bytes_hashed':True,
 'archive_created':False,'compiler_executed':False,'proof_acceptance':False,'full_port_complete':False}
target=H/'metadata-census.json'
with target.open('x') as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
raw=target.read_bytes();print(json.dumps({'report':{'path':str(target),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)},
 'build_census':report['build_census'],'outer_census':report['outer_census'],'commands':len(receipts),'markers':dict(markers),
 'external_declared_input_count':report['external_declared_input_count'],'leaders':len(union),'controls':len(controls),
 'new_controls':report['new_control_pids'],'fresh_absence_observed':False,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
