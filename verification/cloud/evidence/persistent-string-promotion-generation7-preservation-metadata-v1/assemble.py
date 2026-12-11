#!/usr/bin/env python3
"""Finite retained-JSON derivation only; no native payload or process reads."""
from pathlib import Path
import copy,hashlib,json,stat
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence';H=Path(__file__).parent
checked={}
def enc(v): return (json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def sha(b): return hashlib.sha256(b).hexdigest()
def ref(p,h): return {'path':str(p),'sha256':h}
def read(r):
 p=Path(r['path']);assert p.is_relative_to(C) and p.resolve()==p
 a=p.stat();assert stat.S_ISREG(a.st_mode) and a.st_nlink==1 and a.st_size<=16*2**20
 b=p.read_bytes();z=p.stat();assert (a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns)==(z.st_dev,z.st_ino,z.st_size,z.st_mtime_ns)
 assert len(b)==a.st_size and sha(b)==r['sha256'];checked[str(p)]=r['sha256'];return json.loads(b)
def put(name,v):
 b=enc(v);p=H/name
 with p.open('xb') as f:f.write(b)
 return dict(ref(p,sha(b)),bytes=len(b))
BASE=ref(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab')
SEED=ref(E/'persistent-string-promotion-boundary-selection-v9-draft/history-selection.json','d69aaa3ab42f600473dfd6dfee74bf1e6fa7a44ece6f68ee3a1a5b11c7d8cff4')
P=E/'persistent-string-promotion-generation7-failure-independent-v1'
RESULTS=ref(P/'results.json','2f7634278e57a6fe14ba97cd7bd184f6cb697cf064593db9389f8afa48d05603')
PEER=ref(C/'persistent-string-promotion-generation7-failure-independent-review-v1.json','f7f0fe0404ebd40c268cefed138dbf2ea5d893238c0b69e93a3e32f0a5c5d9a5')
ROOT=ref(C/'persistent-string-promotion-v7-failure-root-metadata-disposition-v1.json','e7b5515cdc1ea5c249836999ed8c10b3c02cf55eefa6d3b31980f94989ba9834')
COLLECTION=ref(E/'persistent-string-promotion-gate-materialization-root-launch-v8/guard-tool-terminal-collection.json','643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c')
LAUNCH=ref(E/'persistent-string-promotion-actual-launch-v7/launch-start.json','600e8c982a8750ef53a9893be751865b1e4ab256058c5e94f74088c18c04a5fe')
OUTCOME=ref(E/'persistent-string-promotion-actual-launch-v7/outer-outcome.json','d3d99ee8cf2ad41084fa414b45114e6623005ad2854247b70c3f821872bb3676')
PREFLIGHT=ref(E/'persistent-string-promotion-actual-launch-v7/preflight.json','07d12308a9b9cd80e94157c59426a4d7c3350c7c55a2802109e4540f6fbd7495')
FAILED=ref('/workspace/.proof-native/linux-persistent-string-promotion-v7/partial-extension-result.json','d92fe342c826721785a5fa635a53e3ad0efa8615646eb7c98396cb0de7ece100')
GATE=ref(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json','b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b')
def main():
 base=read(BASE);seed=read(SEED);results=read(RESULTS);peer=read(PEER);root=read(ROOT);collection=read(COLLECTION)
 for v in [base,results,peer,root,collection]:assert v['proof_acceptance'] is False and v['full_port_complete'] is False
 assert results['failure_accountability_review_passed'] is True and results['blocking_findings']==[]
 copies=results['retained_copies']
 def retained(r):
  z=copies[r['path']];assert z['sha256']==r['sha256'];assert Path(z['path']).is_relative_to(P/'retained');return read(z)
 launch=retained(LAUNCH);outcome=retained(OUTCOME);preflight=retained(PREFLIGHT);failed=retained(FAILED)
 retainedbase=retained(BASE);assert retainedbase==base
 cm=read(results['history_control_metadata']);rm=read(results['receipt_metadata'])
 prior=copy.deepcopy(seed['leaders']);priorcontrols=copy.deepcopy(base['all_known_control_pids'])
 assert seed['jobs']==base['jobs']==cm['prior_jobs'] and seed['control_pids']==priorcontrols==cm['prior_controls']
 assert prior==cm['prior_leaders'] and len(prior)==585 and len(priorcontrols)==59 and len(base['jobs'])==11
 assert [j['session_id'] for j in base['jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293]
 commands=failed['commands'];rows=rm['rows'];assert len(commands)==len(rows)==118
 new=[];receiptrefs=[];retainedrefs=[];codes=[];parents=set();failedreceipt=None
 for c,row in zip(commands,rows):
  r=ref(c['receipt'],c['receipt_sha256']);rc=copies[r['path']]
  assert row['label']==c['label'] and row['receipt']==r and row['retained_receipt']==rc
  v=retained(r);leader=v['leader'];assert leader==row['leader']
  assert set(leader)=={'pid','ppid','pgrp','rss_bytes','start_ticks','state'}
  for k in ['pid','ppid','pgrp','start_ticks']:assert type(leader[k]) is int and leader[k]>0
  assert type(leader['rss_bytes']) is int and leader['rss_bytes']>=0 and leader['pgrp']==leader['pid']
  assert isinstance(leader['state'],str) and len(leader['state'])==1
  assert v['proof_acceptance'] is False and v['full_port_complete'] is False
  new.append(copy.deepcopy(leader));parents.add(leader['ppid']);receiptrefs.append(r);retainedrefs.append(rc);codes.append(v['exit_code'])
  if c is commands[-1]:failedreceipt=v
 assert codes==[0]*117+[1] and parents=={166363}
 assert commands[-1]['label']=='compile_AguaLArenaNameStringPromotionPreparation' and 'stop_action' not in failedreceipt
 assert receiptrefs[-1]['sha256']=='2d85ff82b6ecfe8543b27228fd4d639e0b4129975419a740cca6221ce8d1088d'
 observations=preflight['prior_group_scan']['observations'];by={r['pid']:r for r in observations};assert len(by)==len(observations)
 chain=[];pid=launch['launcher_pid']
 while True:
  r=by[pid];raw=r['raw_stat'];i=raw.rfind(')');f=raw[i+2:].split()
  decoded={'pid':int(raw.split(' ',1)[0]),'state':f[0],'ppid':int(f[1]),'pgrp':int(f[2]),'start_ticks':int(f[19])}
  assert all(r[k]==v and type(r[k]) is type(v) for k,v in decoded.items());chain.append(copy.deepcopy(r))
  if pid==599:break
  pid=r['ppid'];assert len(chain)<=5
 assert [r['pid'] for r in chain]==[166347,166346,166345,166343,599]
 assert chain[-1]['ppid']==0 and chain[-1]['pgrp']==599 and chain[-1]['start_ticks']==1908
 newcontrols=sorted({r['pid'] for r in chain[:-1]}|parents);assert newcontrols==[166343,166345,166346,166347,166363]
 leaders=prior+new;controls=sorted(set(priorcontrols)|set(newcontrols))
 assert len(leaders)==703 and len({(r['pid'],r['start_ticks']) for r in leaders})==703 and len(controls)==64 and 599 not in controls
 assert cm['new_leaders']==new and cm['all_recorded_leaders']==leaders and cm['new_control_pids']==newcontrols and cm['all_control_pids']==controls
 assert cm['recorded_launcher_ancestry']==chain and cm['new_receipt_refs']==receiptrefs and cm['complete_control_union_accepted'] is False
 start=collection['start'];polls=collection['collections'];assert set(start)=={'tool','arguments','tool_result'} and len(polls)==4
 assert start['tool']=='exec_command' and start['tool_result']['session_id']==48634 and 'exit_code' not in start['tool_result']
 for i,w in enumerate(polls):
  assert set(w)=={'tool','arguments','tool_result','recorded_utc'} and w['tool']=='write_stdin'
  assert w['arguments']['session_id']==48634 and w['arguments'].get('chars','')==''
  assert isinstance(w['recorded_utc'],str) and w['recorded_utc']
  if i<3:assert w['tool_result']['session_id']==48634 and 'exit_code' not in w['tool_result']
  else:assert w['tool_result']['exit_code']==1 and 'session_id' not in w['tool_result']
 for k in ['tool','arguments','tool_result']:assert collection[k]==polls[-1][k]
 assert collection['session_id']==48634 and collection['direct_tool_terminal_collected'] is True
 chunks=[w['tool_result']['chunk_id'] for w in [start]+polls];assert chunks==['9c7cf9','945b4f','9a35e0','e98a5f','d92acb']
 assert outcome['producer_exit_code']==outcome['outer_exit_code']==1
 job={'actual_command_count':118,'all_command_receipts_listed':True,'collection':COLLECTION,'collection_schema':collection['schema'],'control_pids':newcontrols,'exit_code':1,'launch_start':LAUNCH,'outcome':OUTCOME,'outcome_schema':outcome['schema'],'preservation':None,'receipt_refs':receiptrefs,'role':'ordinary_proof_or_audit','session_id':48634}
 assert set(job)==set(base['jobs'][7]) and len(job)==13
 jobs=copy.deepcopy(base['jobs'])+[job];assert jobs[:11]==base['jobs'] and jobs[3]['session_id'] is None
 history={'schema':'persistent_string_promotion_generation7_preservation_history_metadata_v1','issuer':'source_candidate','all_jobs_since_disposition_listed':False,'all_command_receipts_listed':True,'prior_history':BASE,'retained_prior_history':copies[BASE['path']],'prior_vector_support':SEED,'prior_gate':GATE,'prior_preflight':PREFLIGHT,'retained_preflight':copies[PREFLIGHT['path']],'root_failure_metadata':ROOT,'failure_independent_review':PEER,'failure_results':RESULTS,'failure_history_control_metadata':results['history_control_metadata'],'failure_receipt_metadata':results['receipt_metadata'],'retained_census':results['generation_stat_census'],'actual_tool_collection':COLLECTION,'actual_session':48634,'actual_exit_code':1,'actual_tool_chunks':chunks,'command_receipts':receiptrefs,'retained_command_receipts':retainedrefs,'failed_label':commands[-1]['label'],'failed_receipt':receiptrefs[-1],'failed_receipt_stop_action_key_absent':True,'prior_job_count':11,'job_count':12,'jobs':jobs,'prior_leaders':prior,'prior_controls':priorcontrols,'new_leaders':new,'new_controls':newcontrols,'leaders':leaders,'required_absent_pids':controls,'recorded_launcher_ancestry':chain,'observed_per_attempt_control_rows':chain[:-1],'excluded_persistent_executor':{'pid':599,'recorded_row':chain[-1],'observed_parent_boundary':True,'scope':'Recorded common persistent executor boundary; excluded by explicit root scope instruction.'},'producer_control_basis':{'receipt_parent_ids':sorted(parents),'receipt_count':118,'recorded_producer_ancestry_not_available':True,'no_parent_edge_above_producer_invented':True},'root_control_scope_instruction':'Derive per-attempt recorded ancestors below shared 599 plus all retained receipt parent IDs; metadata derivation only.','root_control_union_acceptance_required':True,'preserved_null_session_job_index':3,'pending_preservation_for_job11':None,'pending_preservation_semantics':'The actual failed job has preservation null; root failure metadata is supporting accountability only. No archive job or archive acceptance is invented.','ordinary_jobs_added_for_metadata':False}
 for k in ['execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','usable_as_origin','current_process_absence_observed','fresh_current_absence_observed','complete_control_union_accepted','whole_failed_generation_archived']:history[k]=False
 hashes={k:sha(enc(v)) for k,v in [('prior_leaders',prior),('new_leaders',new),('leaders',leaders),('required_absent_pids',controls)]}
 assert hashes=={'prior_leaders':'3cae7c0575a980ea26a82a2cd19b0f179f1157fd3fe191a7aa276b47deaef8ad','new_leaders':'ca2950e2cff1dd637d84fcc7a0e7f904ea38046be05183b4649cdcce5ab46af9','leaders':'3a5e11d26a49a202e2753bd47ae3698db41f36287e5298df1b78c9bdc485df11','required_absent_pids':'5562f2711f97eb8693290aa243301da9b6e3d20fa73573c0c3518c48b03073bb'}
 h=put('history.json',history)
 report={'schema':'persistent_string_promotion_generation7_history_metadata_derivation_v1','history':h,'metadata_derivation_passed':True,'blocking_findings':[],'checked_metadata_files':len(checked),'jobs':12,'prior_jobs_preserved':11,'new_leaders':118,'leaders':703,'controls':64,'new_controls':newcontrols,'actual_tool_chunks':chunks,'untimed_start_preserved':True,'prior_null_session_preserved':True,'failed_receipt_stop_action_key_absent':True,'vector_sha256':hashes,'native_payload_or_process_reads':False,'proof_acceptance':False,'full_port_complete':False,'complete_control_union_accepted':False,'whole_failed_generation_archived':False}
 r=put('derivation-report.json',report);m=put('checked-metadata.json',checked)
 print(json.dumps({'history':h,'report':r,'checked_metadata':m,'counts':[12,703,64],'new_controls':newcontrols},sort_keys=True))
if __name__=='__main__':main()
