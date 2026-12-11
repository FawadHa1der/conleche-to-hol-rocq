"""Finite retained-history assembly. Only root may run the explicit --issue mode.

No process scan, archive/payload read, boundary preparation, gate or proof job.
"""
import datetime,hashlib,json,re,stat,sys
from pathlib import Path
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence'
DEST=E/'persistent-string-promotion-post-history-root-v11'
BASE=E/'persistent-string-promotion-boundary-bindings-v5/post-disposition-history.json'
BASE_SHA='8f96376624f9be7ba075d68d57096694b41ba7af48b15d97ac8f0ee716e7d57a'
PRE=E/'persistent-string-promotion-generation5-preservation-metadata-v1/history.json'
PRE_SHA='f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113'
DELTA=E/'persistent-string-promotion-generation5-preservation-post-history-v1/attempt02/history.json'
DELTA_SHA='d1ca965c059e4300efaf435035980b5397fcf1c94dc03f9aa28af033a23fc891'
FRAGMENT=DELTA.parent/'preservation-job-fragment.json'
FRAGMENT_SHA='0b54816dda5b4fbfbe76b5de39de704575a8c5d1d93a1117ec512f41624b7f6f'
DISPOSITION=C/'persistent-string-promotion-generation5-failure-preservation-root-disposition-v1.json'
DISPOSITION_SHA='91fe0ac244407fd4b30335547efe76a3a179f20ec7f95d27897452856f1c6e79'
PEER=C/'persistent-string-promotion-generation5-preservation-independent-actual-review-v1.json'
PEER_SHA='87799efdce0474a05c12cb8cfd93121afd0ae080ea6138ba9aa5a4668418754b'
ROOT_ACTUAL=C/'persistent-string-promotion-generation5-preservation-root-actual-review-v1.json'
ROOT_ACTUAL_SHA='18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996'
FAILED_COLLECTION=E/'persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json'
FAILED_COLLECTION_SHA='f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80'
FAILED_OUT=E/'persistent-string-promotion-actual-launch-v5/outer-outcome.json'
FAILED_OUT_SHA='9a905ef159ee183e24f1b41e8c505c67e990df0356f966bd42a1eb2525e79649'
FAILED_START=FAILED_OUT.parent/'launch-start.json'
FAILED_START_SHA='1517435cad7d542319cee34767303e2f3a6480904483956d16c85874391951ad'
JOB_KEYS=set('session_id role collection outcome launch_start collection_schema outcome_schema exit_code receipt_refs actual_command_count all_command_receipts_listed control_pids preservation'.split())
HISTORY_KEYS=set('schema issuer recorded_utc root_disposition all_jobs_since_disposition_listed all_command_receipts_listed jobs all_known_control_pids proof_acceptance full_port_complete'.split())
checked={}
def need(v,m):
 if not v:raise ValueError(m)
def ref(p,h):return {'path':str(p),'sha256':h}
def encoded(d):return (json.dumps(d,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def digest(b):return hashlib.sha256(b).hexdigest()
def same(a,b):return encoded(a)==encoded(b)
def utc(s):
 need(type(s)is str,'UTC text');t=datetime.datetime.fromisoformat(s);need(t.utcoffset()==datetime.timedelta(0),'UTC offset');return t
def false(d):need(d['proof_acceptance']is False and d['full_port_complete']is False,'no acceptance')
def read(p,h):
 p=Path(p);need(p.is_absolute()and p.resolve(strict=True)==p,'canonical metadata path')
 need(p.suffix in ('.json','.py'),'metadata/source only')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1,'regular single-link metadata')
 b=p.read_bytes();a=p.lstat();need(all(getattr(s,k)==getattr(a,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),'metadata identity unchanged')
 d=digest(b);need(h==d,'metadata digest '+str(p));checked[str(p)]=d
 return json.loads(b)
def validate(reader):
 base=reader(BASE,BASE_SHA);pre=reader(PRE,PRE_SHA);delta=reader(DELTA,DELTA_SHA);archive_job=reader(FRAGMENT,FRAGMENT_SHA)
 disposition=reader(DISPOSITION,DISPOSITION_SHA);peer=reader(PEER,PEER_SHA);root=reader(ROOT_ACTUAL,ROOT_ACTUAL_SHA)
 failed=reader(FAILED_COLLECTION,FAILED_COLLECTION_SHA);out=reader(FAILED_OUT,FAILED_OUT_SHA);start=reader(FAILED_START,FAILED_START_SHA)
 need(set(base)==HISTORY_KEYS and base['schema']=='persistent_string_promotion_post_disposition_history_v7'and base['issuer']=='root','exact retained root history')
 need(base['all_jobs_since_disposition_listed']is True and base['all_command_receipts_listed']is True,'prior complete history retained')
 need(len(base['jobs'])==5 and [j['session_id']for j in base['jobs']]==[72360,87689,35992,None,46479],'exact five prior jobs including genuine null session')
 for j in base['jobs']:need(set(j)==JOB_KEYS,'prior closed job fields')
 need(base['all_known_control_pids']==pre['prior_controls']and len(pre['prior_leaders'])==351,'prior351/33 matches retained failure history')
 need(len(pre['leaders'])==466 and len(pre['required_absent_pids'])==38 and pre['actual_session']==73700 and pre['actual_exit_code']==1,'complete failed V5 history')
 need(pre['new_controls']==[105111,105113,105114,105115,105205]and pre['leaders']==pre['prior_leaders']+pre['new_leaders'],'exact V5 delta order and controls')
 need(delta['prior_history']==ref(PRE,PRE_SHA)and delta['prior_leaders']==pre['leaders']and delta['prior_controls']==pre['required_absent_pids'],'delta retains complete failed generation')
 need(len(delta['leaders'])==467 and len(delta['required_absent_pids'])==42 and delta['new_controls']==[109912,109914,109915,109916],'exact archive delta')
 need(delta['leaders']==pre['leaders']+delta['new_leaders']and len(delta['new_leaders'])==1,'one actual archive leader appended')
 need(delta['actual_session']==64642 and delta['actual_exit_code']==0 and delta['per_poll_local_timestamps_available']is False and delta['per_poll_clock_chronology_claimed']is False,'untimed poll wrapper scope retained')
 need(root['new_worker_leader']==delta['new_leaders'][0]and root['new_control_rows']==delta['observed_per_attempt_control_rows'],'root actual confirms exact derived controls')
 need(root['required_next_history_groups']==467 and root['required_next_control_count']==42,'root actual complete union')
 need(disposition['schema']=='persistent_string_promotion_later_failure_preservation_v7'and disposition['issuer']=='root'and disposition['failed_session']==73700 and type(disposition['failed_session'])is int,'exact root preserved failure')
 need(disposition['failed_collection']==ref(FAILED_COLLECTION,FAILED_COLLECTION_SHA)and disposition['preserved_by_sessions']==[64642]and disposition['independent_review']==ref(PEER,PEER_SHA),'exact actual preservation linkage')
 need(peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7'and peer['reviewer']!='root'and peer['blocking_findings']==[],'independent actual preservation review')
 need(disposition['whole_generation_preserved']is disposition['originals_unchanged']is peer['whole_generation_preserved']is peer['originals_unchanged']is True,'complete preserved failure')
 need(disposition['usable_as_origin']is peer['usable_as_origin']is False,'failed generation unusable as origin')
 need(peer['failed_collection']==disposition['failed_collection']and peer['whole_generation_manifest']==disposition['whole_generation_manifest'],'peer same preserved failed generation')
 need(peer['preservation_collections']==[archive_job['collection']],'peer binds actual successful preservation collection')
 manifest=reader(**{'p':disposition['whole_generation_manifest']['path'],'h':disposition['whole_generation_manifest']['sha256']})
 need(manifest['schema']=='persistent_string_promotion_failed_generation_preservation_v5'and manifest['outer_session']==73700 and manifest['outer_exit_code']==1,'exact manifest failure session')
 need(manifest['whole_generation_preserved']is True and manifest['usable_as_origin']is False and manifest['kernel_executed']is False,'manifest preservation-only scope')
 need(failed['session_id']==73700 and failed['tool_result']['exit_code']==1 and len(failed['collections'])==19,'actual failed terminal inventory')
 need([x['tool_result']['chunk_id']for x in [failed['start'],*failed['collections']]]==pre['actual_tool_chunks'],'exact failed return vector')
 need(out['outer_exit_code']==out['producer_exit_code']==1 and out['status']=='producer_failed'and out['schema']=='persistent_string_promotion_recovery_outer_outcome_v7','failed producer outcome')
 need(start['launcher_pid']==105115 and start['root_gate_path']==out['root_gate_path']and start['root_gate_sha256']==out['root_gate_sha256'],'failed start/outcome same gate')
 refs=[{k:x[k]for k in ('path','sha256')}for x in pre['command_receipts']]
 need(len(refs)==115 and len({x['path']for x in refs})==115,'exact complete failed command receipt vector')
 receipts=[reader(x['path'],x['sha256'])for x in refs]
 need([r['leader']for r in receipts]==pre['new_leaders'],'all115 receipt leaders unchanged')
 need(all(r['leader']['ppid']==105205 for r in receipts),'all exact producer parents included')
 need(all(r['exit_code']==0 and r['status']=='command_passed_not_proof_accepted'for r in receipts[:-1]),'first114 receipt successes')
 last=receipts[-1];need(refs[-1]['sha256']=='65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad'and type(last['exit_code'])is int and last['exit_code']==-15 and last['status']=='resource_stopped','raw exact stopped receipt remains negative')
 need(last['stop_action']==[{'pid':105627,'signal':15,'start_ticks':3927349}],'exact recorded stop action')
 for r in receipts:
  false(r);need(utc(out['started_utc'])<=utc(r['started_utc'])<=utc(r['finished_utc'])<=utc(out['finished_utc']),'receipt within actual failed job')
 new_failed={'session_id':73700,'role':'ordinary_proof_or_audit','collection':ref(FAILED_COLLECTION,FAILED_COLLECTION_SHA),'outcome':ref(FAILED_OUT,FAILED_OUT_SHA),'launch_start':ref(FAILED_START,FAILED_START_SHA),'collection_schema':failed['schema'],'outcome_schema':out['schema'],'exit_code':1,'receipt_refs':refs,'actual_command_count':115,'all_command_receipts_listed':True,'control_pids':pre['new_controls'],'preservation':ref(DISPOSITION,DISPOSITION_SHA)}
 need(set(new_failed)==JOB_KEYS and set(archive_job)==JOB_KEYS,'closed exact new job fields')
 need(archive_job['session_id']==64642 and archive_job['role']=='whole_failed_generation_preservation'and archive_job['exit_code']==0 and archive_job['preservation']is None and archive_job['actual_command_count']==1,'exact archive job')
 need(archive_job['all_command_receipts_listed']is True and archive_job['control_pids']==delta['new_controls'],'archive control scope')
 ac=reader(archive_job['collection']['path'],archive_job['collection']['sha256']);ao=reader(archive_job['outcome']['path'],archive_job['outcome']['sha256']);astart=reader(archive_job['launch_start']['path'],archive_job['launch_start']['sha256'])
 need(ac['session_id']==64642 and ac['tool_result']['exit_code']==0 and [x['tool_result']['chunk_id']for x in [ac['start'],*ac['collections']]]==['6f4053','6456f6','4282c6'],'exact successful actual archive return vector')
 need(ao['outer_exit_code']==0 and ao['runner_status']==ao['status']=='command_passed_not_proof_accepted','archive actual success')
 need(archive_job['collection_schema']=='promotion_generation5_preservation_actual_tool_terminal_collection_v1'and archive_job['outcome_schema']=='promotion_generation5_preservation_outer_outcome_v1','explicit generation5 route required')
 aref=archive_job['receipt_refs'][0];ar=reader(aref['path'],aref['sha256'])
 need(ar['leader']==delta['new_leaders'][0]and ar['leader']['ppid']==astart['launcher_pid']==109916 and ar['exit_code']==0,'archive receipt/launcher parent join')
 need(utc(ao['started_utc'])<=utc(ar['started_utc'])<=utc(ar['finished_utc'])<=utc(ao['finished_utc']),'archive receipt within actual job')
 need(utc(base['recorded_utc'])<=utc(out['started_utc'])<=utc(out['finished_utc'])<=utc(failed['recorded_utc'])<=utc(ao['started_utc'])<=utc(ao['finished_utc'])<=utc(ac['recorded_utc'])<=utc(peer['recorded_utc'])<=utc(disposition['recorded_utc']),'complete new job and preservation chronology')
 controls=sorted(set(base['all_known_control_pids'])|set(new_failed['control_pids'])|set(archive_job['control_pids']))
 need(controls==delta['required_absent_pids']and len(controls)==42,'exact complete control union')
 for d in (base,pre,delta,root,disposition,peer,manifest,failed,out,start,ac,ao,astart,ar):false(d)
 jobs=base['jobs']+[new_failed,archive_job]
 need(same(jobs[:5],base['jobs'])and len(jobs)==7,'five old jobs unchanged; exactly two actual jobs appended')
 return base,jobs,controls,disposition
def prospective(reader,recorded):
 base,jobs,controls,disposition=validate(reader)
 need(utc(disposition['recorded_utc'])<=utc(recorded),'history timestamp after preservation disposition')
 return {'schema':base['schema'],'issuer':'root','recorded_utc':recorded,'root_disposition':base['root_disposition'],'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,'jobs':jobs,'all_known_control_pids':controls,'proof_acceptance':False,'full_port_complete':False}
def main():
 need(sys.argv[1:]==['--issue'],'only root explicit issuance mode')
 need(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and sys.dont_write_bytecode and not sys.flags.optimize,'isolated unoptimized Python')
 record=prospective(read,datetime.datetime.now(datetime.timezone.utc).isoformat())
 need(not DEST.exists()and not DEST.is_symlink()and DEST.parent.resolve()==DEST.parent,'fresh exact root output directory')
 DEST.mkdir();path=DEST/'post-disposition-history.json';path.open('xb').write(encoded(record))
 source=Path(__file__);checked[str(source)]=digest(source.read_bytes())
 support={'schema':'persistent_string_promotion_v11_root_history_issuance_metadata_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'checked_files':checked,'history':ref(path,digest(path.read_bytes())),'prior_job_count':5,'new_job_sessions':[73700,64642],'complete_job_count':7,'complete_historical_leaders':467,'complete_known_controls':42,'original_jobs_unchanged':True,'raw_stopped_exit_preserved':-15,'fresh_current_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
 (DEST/'issuance-metadata.json').open('xb').write(encoded(support))
 print(json.dumps({'history':support['history'],'jobs':7,'leaders':467,'controls':42,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
if __name__=='__main__':main()
