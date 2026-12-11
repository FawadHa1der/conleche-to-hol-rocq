"""Strict retained-terminal, raw recorded ancestry and receipt-resource supplement."""
import datetime,hashlib,json,math,shlex
from pathlib import Path
O=Path(__file__).parent;checked={};checks=[]
def raw(p,h=None):
 p=Path(p);assert p.is_relative_to(O)and not p.is_symlink()and p.stat().st_size<=16*2**20;b=p.read_bytes();d=hashlib.sha256(b).hexdigest();assert h is None or h==d;checked[str(p)]=d;return b
def strict(b):
 def pairs(items):
  r={}
  for k,v in items:assert k not in r;r[k]=v
  return r
 return json.loads(b,object_pairs_hook=pairs,parse_constant=lambda v:(_ for _ in()).throw(ValueError(v)))
def doc(p,h=None):return strict(raw(p,h))
def check(name,v):assert v,name;checks.append(name)
def utc(v):
 d=datetime.datetime.fromisoformat(v);assert d.utcoffset()==datetime.timedelta(0);return d
def same(a,b):return json.dumps(a,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(',',':'),allow_nan=False)
r=doc(O/'results.json','2f7634278e57a6fe14ba97cd7bd184f6cb697cf064593db9389f8afa48d05603')
def retained(original):
 row=r['retained_copies'][original];return raw(row['path'],row['sha256'])
collection=strict(retained(r['actual_collection']['path']));C='/workspace/conleche-to-hol-rocq/verification/cloud';E=C+'/evidence'
outcome_raw=retained(E+'/persistent-string-promotion-actual-launch-v7/outer-outcome.json');outcome=strict(outcome_raw)
template=strict(retained(E+'/persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json'))
check('exact full11 schema',set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())and collection['schema']=='persistent_string_promotion_recovery_actual_tool_terminal_collection_v1')
check('primitive actual session and false acceptance',type(collection['session_id'])is int and collection['session_id']==48634 and collection['direct_tool_terminal_collected']is True and collection['proof_acceptance']is collection['full_port_complete']is False)
start=collection['start'];polls=collection['collections'];check('exact start and four timed wrappers',set(start)=={'tool','arguments','tool_result'}and len(polls)==4 and all(set(p)=={'tool','arguments','tool_result','recorded_utc'}for p in polls))
check('actual five ordered chunks',[start['tool_result']['chunk_id']]+[p['tool_result']['chunk_id']for p in polls]==['9c7cf9','945b4f','9a35e0','e98a5f','d92acb'])
argv=list(template['argv']);check('exact reviewed nine argv with sole gate hole',len(argv)==9 and [i for i,x in enumerate(argv)if x is None]==[8]);argv[8]='b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b'
check('exact actual dispatch',start['tool']=='exec_command'and shlex.split(start['arguments']['cmd'])==argv and start['arguments']['workdir']=='/workspace/conleche-to-hol-rocq')
for i,p in enumerate(polls):
 check('poll exact passive arguments '+str(i),p['tool']=='write_stdin'and set(p['arguments'])=={'session_id','chars','yield_time_ms','max_output_tokens'}and type(p['arguments']['session_id'])is int and p['arguments']['session_id']==48634 and p['arguments']['chars']=='')
for v in [start['tool_result'],*[p['tool_result']for p in polls[:-1]]]:
 check('closed nonterminal result',set(v)=={'chunk_id','wall_time_seconds','session_id','original_token_count','output'}and type(v['session_id'])is int and v['session_id']==48634 and v['output']==''and type(v['original_token_count'])is int and v['original_token_count']==0)
last=polls[-1]['tool_result'];check('closed primitive final exit1',set(last)=={'chunk_id','wall_time_seconds','exit_code','original_token_count','output'}and type(last['exit_code'])is int and last['exit_code']==1)
check('top raw terminal equals final poll',all(collection[k]==polls[-1][k]for k in ('tool','arguments','tool_result')))
times=[utc(p['recorded_utc'])for p in polls];check('strict distinct poll times and final collection chronology',times==sorted(times)and len(set(times))==4 and times[-1]<=utc(collection['recorded_utc']))
check('outcome chronology encloses actual polling',utc(outcome['started_utc'])<=times[0]and times[-2]<=utc(outcome['finished_utc'])<=times[-1])
stdout=start['tool_result']['output']+''.join(p['tool_result']['output']for p in polls);value=strict(stdout)
check('complete stdout exact default JSON serialization and typed persisted equality',stdout==json.dumps(value)+'\n'and same(value,outcome))
check('honest failed outer and producer status',outcome['status']=='producer_failed'and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==1 and type(outcome['producer_exit_code'])is int and outcome['producer_exit_code']==1)
h=doc(r['history_control_metadata']['path'],r['history_control_metadata']['sha256']);chain=h['recorded_launcher_ancestry']
for row in chain:
 text=row['raw_stat'];left=text.index(' (');right=text.rindex(') ');tail=text[right+2:].split();decoded={'pid':int(text[:left]),'state':tail[0],'ppid':int(tail[1]),'pgrp':int(tail[2]),'start_ticks':int(tail[19])}
 check('raw recorded ancestry typed equality '+str(row['pid']),all(type(row[k])is type(v)and row[k]==v for k,v in decoded.items()))
check('exact task-service chain and stable service cutoff',[x['pid']for x in chain]==[166347,166346,166345,166343,599]and chain[-1]['ppid']==0 and chain[-1]['start_ticks']==1908 and all(x['start_ticks']>=6108040 for x in chain[:-1]))
check('ancestry actual edges retained',all(x['ppid']==y['pid']for x,y in zip(chain,chain[1:])))
check('exact five proposed current controls',h['new_control_pids']==[166343,166345,166346,166347,166363]and h['new_producer_parent_ids']==[166363])
check('703 leaders and64 controls are union without claim of fresh absence',h['leader_count']==703 and h['control_count']==64 and h['all_control_pids']==sorted(set(h['prior_controls'])|set(h['new_control_pids']))and h['current_process_absence_observed']is False and h['complete_control_union_accepted']is False)
receipts=doc(r['receipt_metadata']['path'],r['receipt_metadata']['sha256']);rows=receipts['rows'];check('exact118 retained receipt rows',len(rows)==118)
for row in rows:
 check('finite declared receipt resources '+row['label'],all(type(row[k])in(int,float)and not isinstance(row[k],bool)and math.isfinite(row[k])and row[k]>=0 for k in ('elapsed_seconds','sampled_peak_group_rss_bytes','minimum_headroom_bytes')))
 check('recorded policy RSS and headroom not exceeded '+row['label'],row['sampled_peak_group_rss_bytes']<=row['policy']['rss_cap_bytes']and row['minimum_headroom_bytes']>=row['policy']['reserve_bytes']and row['elapsed_seconds']<=row['policy']['timeout_seconds'])
 check('exact recorded producer parent '+row['label'],row['leader']['ppid']==166363)
peak=max(rows,key=lambda x:x['sampled_peak_group_rss_bytes']);head=min(rows,key=lambda x:x['minimum_headroom_bytes']);elapsed=max(rows,key=lambda x:x['elapsed_seconds'])
false={'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'kernel_audit_performed':False,'current_process_absence_observed':False,'complete_control_union_accepted':False}
report={'schema':'persistent_string_promotion_generation7_failure_supplemental_terminal_review_v1','checked_files':checked,'checks_passed':len(checks),'checks':checks,'session':48634,'terminal_exit_code':1,'start_chunk':'9c7cf9','poll_chunks':['945b4f','9a35e0','e98a5f','d92acb'],'strict_complete_terminal_verified':True,'stdout_semantically_equals_persisted_outcome':True,'persisted_outcome_bytes_equal_stdout':outcome_raw.decode()==stdout,'raw_recorded_ancestry_reparsed':True,'new_control_pids':h['new_control_pids'],'proposed_leader_count':703,'proposed_control_count':64,'declared_receipt_resource_summary':{'receipt_count':118,'max_sampled_group_rss':{'label':peak['label'],'bytes':peak['sampled_peak_group_rss_bytes']},'minimum_headroom':{'label':head['label'],'bytes':head['minimum_headroom_bytes']},'max_elapsed':{'label':elapsed['label'],'seconds':elapsed['elapsed_seconds']},'all_recorded_receipt_resource_values_within_policy':True,'all_successful_raw_sample_streams_reparsed':False,'failure_raw_sample_stream_reparsed_in_main_review':True},'scope':'Only retained terminal, ancestry, receipt and source/template metadata. Successful receipt resource summaries are authenticated declarations; only failure raw samples were independently recomputed. No new process observation, native payload read, proof, compiler or archive operation.',**false}
b=(json.dumps(report,sort_keys=True,indent=2)+'\n').encode();(O/'supplemental-terminal-review.json').open('xb').write(b)
print(json.dumps({'checks':len(checks),'supplement_sha256':hashlib.sha256(b).hexdigest(),'resource_summary':report['declared_receipt_resource_summary'],'full_port_complete':False},sort_keys=True))
