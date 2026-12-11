"""Independent finite retained-metadata history review; no original runtime payload reads."""
import copy,datetime,hashlib,json,math,re,shlex,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence'
BASE=E/'persistent-string-promotion-generation5-preservation-post-history-v1';H=BASE/'attempt02';OUT=Path(__file__).parent
checked={};checks=[]
def require(v,m):
 if not v:raise ValueError(m)
def check(v,m):require(v,m);checks.append(m)
def raw(p,h=None):
 p=Path(p);require(p.is_relative_to(BASE),'retained packet only')
 s=p.lstat();require(stat.S_ISREG(s.st_mode) and s.st_nlink==1 and p.resolve(strict=True)==p,'regular canonical metadata')
 b=p.read_bytes();a=p.lstat();require(all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'metadata identity')
 d=hashlib.sha256(b).hexdigest();require(h is None or h==d,'metadata digest '+str(p));checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(raw(p,h))
def utc(s):
 d=datetime.datetime.fromisoformat(s);require(d.utcoffset()==datetime.timedelta(0),'UTC');return d
history=doc(H/'history.json','d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891')
validation=doc(H/'validation.json','10867f0d1e610746c44886c5dd087ce0a4af88039c42790149cd1513f24ef8e0')
source=raw(H/'collect.py').decode();data={};by_name={}
for original,ref in validation['retained_metadata_copies'].items():
 p=Path(ref['path']);require(p.parent==H/'retained','exact retained copies directory')
 b=raw(p,ref['sha256']);require(len(b)==ref['bytes'] and validation['checked_files'][original]==ref['sha256'],'original/copy digest join');data[original]=b;by_name[p.name]=b
check(len(data)==20 and len(validation['checked_files'])==22,'all20 retained metadata copies and22 declared source/metadata inputs')
def d(n):return json.loads(by_name[n])
prior=d('prior-history.json');receipt=d('receipt.json');pf=d('preflight.json');col=d('tool-terminal-collection.json');out=d('outer-outcome.json');start=d('launch-start.json');root=d('root-source-review.json');ra=d('root-actual-review.json');recipe=d('launch-recipe.json');template=d('command-template.json')
check(root['issuer']=='root' and root['source_review_passed']is True and root['actual_preservation_authorized_after_fresh_serial_admission']is True,'retained root source authority')
argv=list(template['argv']);check(len(argv)==9 and argv[-1]is None,'exact9 inert root command arguments');argv[-1]='49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'
cmd=d('exact-command-request.json');check(cmd=={'argv':argv,'cmd':shlex.join(argv),'cwd':str(R)},'retained command request independently derived')
def terminal(c):
 require(set(c)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'closed11 fields')
 require(c['schema']=='promotion_generation5_preservation_actual_tool_terminal_collection_v1' and c['session_id']==64642 and type(c['session_id'])is int,'exact64642 schema/session')
 require(c['direct_tool_terminal_collected']is True and c['proof_acceptance']is False and c['full_port_complete']is False,'direct terminal no proof')
 require(type(c['collections'])is list and len(c['collections'])==2,'exact two polls')
 calls=[c['start'],*c['collections']];require([x['tool_result']['chunk_id']for x in calls]==['6f4053','6456f6','4282c6'],'exact three chunks')
 for i,call in enumerate(calls):
  require(set(call)=={'tool','arguments','tool_result'},'exact untimed wrapper')
  a=call['arguments'];v=call['tool_result']
  if i==0:require(call['tool']=='exec_command' and a['cmd']==shlex.join(argv) and a['workdir']==str(R) and set(a)<=set('cmd workdir max_output_tokens yield_time_ms tty'.split()) and a.get('tty',False)is False,'exact start dispatch')
  else:require(call['tool']=='write_stdin' and a['session_id']==64642 and type(a['session_id'])is int and a.get('chars','')=='' and set(a)<=set('session_id chars yield_time_ms max_output_tokens'.split()),'exact poll arguments')
  for k in ('max_output_tokens','yield_time_ms'):require(type(a[k])is int and a[k]>0,'positive tool argument')
  require(set(v)<=set('chunk_id wall_time_seconds exit_code original_token_count output session_id'.split()) and set('chunk_id wall_time_seconds original_token_count output'.split())<=set(v),'raw result shape')
  require(type(v['output'])is str and type(v['original_token_count'])is int and v['original_token_count']>=0,'raw output metadata')
  require(type(v['wall_time_seconds'])in(int,float)and math.isfinite(v['wall_time_seconds'])and v['wall_time_seconds']>=0,'raw finite elapsed')
  if i<2:require(v.get('session_id')==64642 and type(v['session_id'])is int and 'exit_code'not in v,'nonterminal raw session')
  else:require(v.get('exit_code')==0 and type(v['exit_code'])is int and 'session_id'not in v,'actual successful terminal')
 require(all(c[k]==calls[-1][k]for k in ('tool','arguments','tool_result')),'top equals last return')
 require(''.join(x['tool_result']['output']for x in calls)==json.dumps(out,sort_keys=True)+'\n','exact unchanged raw stdout')
 require(utc(out['started_utc'])<=utc(out['finished_utc'])<=utc(c['recorded_utc']),'enclosing time only')
terminal(col);checks.append('independent exact64642 untimed terminal predicate passes')
check(d('tool-start-return.json')==col['start'] and d('tool-poll001-return.json')==col['collections'][0] and d('tool-poll002-return.json')==col['collections'][1],'three separately retained raw wrappers unchanged')
for label,mutate in [
 ('wrong session',lambda x:x.update(session_id=64643)),
 ('missing poll',lambda x:x['collections'].pop(0)),
 ('swapped polls',lambda x:x['collections'].reverse()),
 ('invented poll timestamp',lambda x:x['collections'][0].update(recorded_utc='2026-12-11T01:14:04+00:00')),
 ('changed stdout',lambda x:x['collections'][-1]['tool_result'].update(output='')),
 ('changed top terminal',lambda x:x['tool_result'].update(exit_code=1)),
 ('wrong command',lambda x:x['start']['arguments'].update(cmd='true'))]:
 bad=copy.deepcopy(col);mutate(bad)
 try:terminal(bad)
 except (ValueError,KeyError,IndexError):checks.append('reject '+label)
 else:raise AssertionError('mutation admitted '+label)
check(receipt['command']==recipe['worker_command_argv']==out['command_argv']==pf['command_argv'],'exact worker argv metadata join')
check(receipt['runner_sha256']==recipe['runner']['sha256']and receipt['cwd']==str(R)and receipt['executable']==recipe['python'],'runner/interpreter/cwd metadata join')
check(receipt['exit_code']==out['outer_exit_code']==0 and type(receipt['exit_code'])is int and receipt['status']==out['status']==out['runner_status']=='command_passed_not_proof_accepted'and receipt['failure']is None,'actual successful preservation command only')
check(receipt['policy']['timeout_seconds']==600 and receipt['policy']['rss_cap_bytes']==2*2**30 and receipt['policy']['reserve_bytes']==7*2**30,'unchanged600s2GiB7GiB policy')
attempt=Path(out['attempt']);require(str(attempt/'receipt.json')in data,'retained exact receipt path');check(hashlib.sha256(data[str(attempt/'receipt.json')]).hexdigest()==out['receipt_sha256'],'exact outcome receipt digest')
check(set(receipt['evidence_files'])==set('admission.json command.log final-memory.json request.json samples.jsonl'.split()),'complete five raw metadata evidence files')
check(all(hashlib.sha256(by_name['job-'+n]).hexdigest()==h for n,h in receipt['evidence_files'].items()),'all five raw metadata digests')
extra={str(E/'persistent-string-promotion-generation5-preservation-actual-v1'/n):hashlib.sha256(by_name[n]).hexdigest()for n in ('preflight.json','launch-start.json','group-absence.json')}
check(receipt['inputs']==pf['checked_inputs']|extra and len(receipt['inputs'])==2550,'complete2550 input declaration closure without input payload reads')
check(len(recipe['exact_input_sha256'])==2482 and all(pf['checked_inputs'].get(p)==h for p,h in recipe['exact_input_sha256'].items()),'complete2482 declared source recipe inclusion')
check(set(receipt['outputs'])==set(recipe['expected_output_paths']) and history['declared_archive_outputs']==receipt['outputs'],'exact four declared archive outputs without archive read')
chain=pf['launcher_observed_ancestry'];check(len(chain)==5,'five raw observed ancestry rows')
for row in chain:
 raw_stat=row['raw_stat'];a=raw_stat.find(' (');b=raw_stat.rfind(') ');require(a>0 and b>a+1 and int(raw_stat[:a])==row['pid'],'raw stat header')
 f=raw_stat[b+2:].split();require(len(f)>=50 and all(re.fullmatch('-?[0-9]+',s)for s in f[1:]),'complete raw numeric stat')
 expected={'pid':row['pid'],'ppid':int(f[1]),'pgrp':int(f[2]),'start_ticks':int(f[19]),'state':f[0],'raw_stat':raw_stat};require(row==expected,'independent raw stat identity reparse')
checks.append('all five ancestry rows independently reparsed')
check([x['pid']for x in chain]==[109916,109915,109914,109912,599] and all(a['ppid']==b['pid']for a,b in zip(chain,chain[1:]))and chain[-1]['ppid']==0,'observed parent chain without PID arithmetic')
check(start['launcher_pid']==chain[0]['pid']==receipt['leader']['ppid'],'launcher and actual worker parent join')
def union(h):
 require(h['prior_leaders']==prior['leaders'] and h['prior_controls']==prior['required_absent_pids'],'complete prior rows retained')
 require(h['new_leaders']==[receipt['leader']] and h['leaders']==prior['leaders']+[receipt['leader']],'exact ordered leader append')
 require(len(h['leaders'])==467 and len({x['pid']for x in h['leaders']})==467,'distinct467 leaders')
 for x in h['leaders']:
  require(set(x)=={'pid','pgrp','ppid','rss_bytes','start_ticks','state'},'closed leader')
  for k in ('pid','pgrp','start_ticks'):require(type(x[k])is int and x[k]>0,'positive leader integer')
  for k in ('ppid','rss_bytes'):require(type(x[k])is int and x[k]>=0,'nonnegative leader integer')
  require(x['pid']==x['pgrp'] and type(x['state'])is str and len(x['state'])==1 and x['state']in 'RSDZTWtXxKWPI','valid group state')
 require(h['observed_per_attempt_control_rows']==chain[:-1] and h['excluded_persistent_executor']['observation']==chain[-1],'exact observed control/exclusion partition')
 require(h['new_controls']==sorted(x['pid']for x in chain[:-1]),'new observed controls')
 require(h['required_absent_pids']==sorted(set(prior['required_absent_pids'])|set(h['new_controls'])) and len(h['required_absent_pids'])==42 and 599 not in h['required_absent_pids'],'complete42 union excludes shared599')
union(history);checks.append('complete ordered467 leader and42 control union')
for label,mutate in [('lost old leader',lambda x:x['leaders'].pop(0)),('lost control',lambda x:x['required_absent_pids'].pop()),('included shared executor',lambda x:x['required_absent_pids'].append(599)),('wrong control source',lambda x:x['new_controls'].append(109919)),('changed new receipt parent',lambda x:x['new_leaders'][0].update(ppid=109915))]:
 bad=copy.deepcopy(history);mutate(bad)
 try:union(bad)
 except (ValueError,KeyError,IndexError):checks.append('reject '+label)
 else:raise AssertionError('mutation admitted '+label)
check(len(prior['leaders'])==466 and len(prior['required_absent_pids'])==38,'prior466/38 scope')
check(pf['required_absent_pids']==prior['required_absent_pids'] and d('group-absence.json')==pf['group_absence'] and pf['group_absence']['groups']==sorted(x['pgrp']for x in prior['leaders']),'retained admission group/control projection')
check(ra['new_worker_leader']==receipt['leader'] and ra['new_control_rows']==chain[:-1]and ra['required_next_history_groups']==467 and ra['required_next_control_count']==42,'root actual union corroborates metadata derivation')
check(history['per_poll_local_timestamps_available']is False and history['per_poll_clock_chronology_claimed']is False and ra['per_poll_local_recorded_utc_available']is False,'missing poll timestamp metadata explicitly retained')
check(all(history[k]is False for k in ('future_admission_anchor_finalized','fresh_current_absence_observed','archive_bytes_read_hashed_or_decoded','whole_generation_preservation_accepted','usable_as_origin','compiler_launch_authorized','execution_authorization','proof_acceptance','full_port_complete')),'no fresh absence/archive acceptance/proof authority')
check(history['independent_actual_acceptance_and_root_final_disposition_pending']is True,'history delta is not final V11 admission history')
raw(Path(__file__))
review={'schema':'persistent_string_promotion_generation5_post_history_independent_metadata_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'review_passed':True,'blocking_findings':[],'checks':checks,'check_count':len(checks),'checked_files':checked,'history':{'path':str(H/'history.json'),'sha256':checked[str(H/'history.json')]},'validation':{'path':str(H/'validation.json'),'sha256':checked[str(H/'validation.json')]},'source':{'path':str(H/'collect.py'),'sha256':checked[str(H/'collect.py')]},'complete_leaders':467,'complete_controls':42,'runtime_input_map_rehashed':False,'archive_bytes_read_hashed_or_decoded':False,'original_runtime_metadata_paths_opened':False,'source_and_retained_metadata_only':True,'future_admission_anchor_finalized':False,'whole_generation_preservation_accepted':False,'fresh_current_absence_observed':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Independent review of finite retained metadata copies, exact64642 untimed raw calls and ordered control/leader union. No actual archive, process scan, source promotion or proof action. Future complete V11 jobs/dispositions/fresh boundary remain required.'}
p=OUT/'review.json'
with p.open('x')as f:json.dump(review,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
print(json.dumps({'review':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'checks':len(checks),'files':len(checked),'leaders':467,'controls':42,'full_port_complete':False},sort_keys=True))
