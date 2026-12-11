"""Independent source/retained-JSON history review; never executes assembler or scans processes."""
import ast,datetime,hashlib,json,math,re,stat
from pathlib import Path
C=Path('/workspace/conleche-to-hol-rocq/verification/cloud');E=C/'evidence'
A=E/'persistent-string-promotion-generation6-preservation-metadata-v1';H=A/'independent-review'
checked={};buffers={};checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(x):return(json.dumps(x,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def read(p,h=None):
 p=Path(p);need(p.is_relative_to(C)and p.suffix in ('.json','.py'),'finite source/retained JSON domain')
 s=p.lstat();need(stat.S_ISREG(s.st_mode)and s.st_nlink==1 and p.resolve()==p and 0<s.st_size<=16*2**20,'bounded canonical source/metadata')
 b=p.read_bytes();t=p.lstat();need(len(b)==s.st_size and all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_dev','st_ino','st_size','st_nlink','st_mtime_ns','st_ctime_ns')),'stable source/metadata identity')
 d=sha(b)
 if h is not None:need(d==h,'exact source/metadata pin')
 if str(p)in checked:need(checked[str(p)]==d,'repeated stable pin')
 checked[str(p)]=d;buffers[str(p)]=b;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
source=read(A/'assemble-v2.py','7ee8ed2f5504eeaa94a5202a2bd3cbd815dec87b215c85c5c16b9748bb4961da')
history=doc(A/'history.json','73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a')
report=doc(A/'derivation-report.json','f88dd12b7ffa19578654191b43518d1af74d1e9296da52a964531568deaa5320')
need(report['history']==ref(A/'history.json')and report['checks_passed']is True,'author report binds exact history')
need(len(report['checked_files'])==132 and set(report['file_sizes'])==set(report['checked_files']),'complete finite132 metadata derivation inputs')
for p,h in report['checked_files'].items():need(len(read(p,h))==report['file_sizes'][p],'author declared input byte size')
need(sum(report['file_sizes'].values())<=64*2**20,'author finite64MiB metadata bound')
prior_result=doc(H/'prior-control-derivation-tool-return.json');pr=prior_result['tool_result'];need(pr['chunk_id']=='d1c58f'and pr['exit_code']==0,'retained independent prior derivation actual terminal')
prior_summary=json.loads(pr['output']);need(prior_summary['bounded_files_rehashed']==121 and prior_summary['ordered_receipts_and_new_leaders']==115,'retained prior control derivation scope')
peer=doc(history['failure_independent_review']['path'],history['failure_independent_review']['sha256']);root=doc(history['root_failure_metadata']['path'],history['root_failure_metadata']['sha256'])
need(peer['failure_accountability_review_passed']is True and peer['blocking_findings']==[]and root['independent_review']==history['failure_independent_review'],'root and peer failure metadata join')
need(root['complete_control_union_accepted']is False,'root remains metadata only')
def original(p):
 p=str(p);r=peer['retained_copies'][p];rr=root['retained_copies'][p]
 need(r=={k:rr[k]for k in ('path','sha256')}and peer['checked_files'][r['path']]==r['sha256'],'root peer retained-copy descriptor agreement')
 raw=read(r['path'],r['sha256']);need(len(raw)==rr['bytes'],'retained-copy byte declaration')
 return json.loads(raw),{'path':p,'sha256':r['sha256']},r
prior,priorref,priorcopy=original(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json')
pre,preref,_=original(E/'persistent-string-promotion-actual-launch-v6/preflight.json')
start,startref,_=original(E/'persistent-string-promotion-actual-launch-v6/launch-start.json')
outcome,outref,outcopy=original(E/'persistent-string-promotion-actual-launch-v6/outer-outcome.json')
collection,colref,_=original(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-tool-terminal-collection.json')
partial,_,_=original('/workspace/.proof-native/linux-persistent-string-promotion-v6/partial-extension-result.json')
hm=doc(history['failure_history_control_metadata']['path'],history['failure_history_control_metadata']['sha256'])
need(priorref['sha256']=='f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f','accepted D6 prior history exact')
need(same(history['jobs'][:7],prior['jobs'])and len(prior['jobs'])==7,'prior seven jobs primitive-type field equivalent')
prior_serial=json.dumps(prior['jobs'],sort_keys=True,separators=(',',':')).encode();new_serial=json.dumps(history['jobs'][:7],sort_keys=True,separators=(',',':')).encode()
need(prior_serial==new_serial and sha(prior_serial)==report['unchanged_prior_job_serialization_sha256'],'prior seven exact canonical byte serialization')
need(history['prior_job_count']==7 and history['preserved_null_session_job_index']==3 and history['jobs'][3]['session_id']is None,'genuine historical null session preserved')
gate=pre['root_scheduling_gate'];baseline={'prior_gate':gate['gate'],'prior_preflight':preref,'prior_leaders':gate['leaders'],'prior_controls':gate['required_absent_pids']}
need(set(baseline)<=set(history),'exact four baseline vector/anchor keys present')
for k,v in baseline.items():need(same(history[k],v),'exact baseline '+k)
need(history['prior_controls']==prior['all_known_control_pids']and len(history['prior_leaders'])==467 and len(history['prior_controls'])==42,'prior467/42 independently joined')
new=[];refs=[];labeled=[]
for i,c in enumerate(partial['commands']):
 rec,rr,_=original(c['receipt']);need(rr['sha256']==c['receipt_sha256'],'ordered command receipt digest')
 leader=rec['leader'];need(set(leader)=={'pid','pgrp','ppid','start_ticks','rss_bytes','state'},'closed leader record')
 need(all(type(leader[k])is int and leader[k]>0 for k in ('pid','pgrp','start_ticks'))and leader['pid']==leader['pgrp'],'primitive positive leader identity')
 need(all(type(leader[k])is int and leader[k]>=0 for k in ('ppid','rss_bytes'))and type(leader['state'])is str and len(leader['state'])==1 and leader['state']in'RSDZTWtXxKWPI','closed leader parent/state')
 need(type(rec['exit_code'])is int and (rec['exit_code']==0 if i<len(partial['commands'])-1 else rec['exit_code']==-15 and rec['status']=='resource_stopped'),'ordered receipt status')
 new.append(leader);refs.append(rr);labeled.append({'label':c['label'],**rr})
need(len(new)==115 and partial['commands'][-1]['label']=='compile_AguaLArenaPoolCopy0','exact115 commands ending failed PoolCopy0')
need(same(history['new_leaders'],new)and same(history['command_receipts'],labeled),'entire ordered new leader/receipt vector')
leaders=history['prior_leaders']+new
need(same(history['leaders'],leaders)and len(leaders)==len({(x['pid'],x['pgrp'],x['start_ticks'])for x in leaders})==len({x['pgrp']for x in leaders})==582,'entire ordered582 leader union')
observations={r['pid']:r for r in pre['prior_group_scan']['observations']};need(len(observations)==len(pre['prior_group_scan']['observations']),'no duplicate recorded observation PID')
def parse(row):
 raw=row['raw_stat'];head,sep,tail=raw.rstrip('\n').rpartition(') ');p,opening,_=head.partition(' (');parts=tail.split()
 need(sep and opening and re.fullmatch('[1-9][0-9]*',p)is not None and int(p)==row['pid'],'strict raw stat PID frame')
 need(len(parts)>=50 and len(parts[0])==1 and parts[0]in'RSDZTWtXxKWPI'and all(re.fullmatch('-?[0-9]+',x)for x in parts[1:]),'strict raw stat fields')
 d={'pid':int(p),'ppid':int(parts[1]),'pgrp':int(parts[2]),'start_ticks':int(parts[19]),'state':parts[0],'raw_stat':raw}
 need(all(d[k]>=0 for k in ('ppid','pgrp','start_ticks'))and all(type(d[k])is type(v)and d[k]==v for k,v in row.items()),'strict retained structured/raw identity')
 return d
chain=[];pid=start['launcher_pid']
while pid:
 need(pid in observations and pid not in [x['pid']for x in chain],'connected acyclic retained ancestry')
 r=parse(observations[pid]);chain.append(r);pid=r['ppid']
need([r['pid']for r in chain]==[132230,132229,132228,132226,599]and chain[-1]['start_ticks']==1908 and chain[-1]['ppid']==0,'exact shared599 boundary')
parents={x['ppid']for x in new};need(parents=={132233}and 132233 not in observations,'producer only receipt-derived; no invented observed edge')
controls=sorted({r['pid']for r in chain[:-1]}|parents);allcontrols=sorted(set(history['prior_controls'])|set(controls))
need(controls==[132226,132228,132229,132230,132233]and same(history['new_controls'],controls)and same(history['required_absent_pids'],allcontrols)and len(allcontrols)==47,'exact47 control union')
need(same(history['recorded_launcher_ancestry'],chain)and same(history['observed_per_attempt_control_rows'],[{**r,'ppid_from_raw_stat':r['ppid']}for r in chain[:-1]]),'complete raw ancestry and task-row projection')
need(history['excluded_persistent_executor']['pid']==599 and same(history['excluded_persistent_executor']['recorded_row'],chain[-1]),'full excluded service evidence retained')
need(same(hm['new_leaders'],new)and same(hm['all_recorded_leaders'],leaders)and same(hm['all_control_pids'],allcontrols),'matches prior independently derived metadata')
returns=[collection['start'],*collection['collections']];chunks=[x['tool_result']['chunk_id']for x in returns]
need(chunks==['fcfa63','56550b','3783ba','f9ae8f','a367fe','53318d','8aa122']==history['actual_tool_chunks'],'all seven actual chunks retained')
need(set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'full11 collection shape')
rawstart,_,_=original(E/'persistent-string-promotion-gate-materialization-root-launch-v6/guard-start.json')
need(same(rawstart,returns[0])and set(rawstart)=={'tool','arguments','tool_result'}and rawstart['tool']=='exec_command','unchanged raw start with no invented timestamp')
lasttime=None
for i,call in enumerate(returns):
 tr=call['tool_result'];need(type(tr['chunk_id'])is str and tr['chunk_id']and type(tr['output'])is str,'raw return chunk/output types')
 need(type(tr['wall_time_seconds'])in(int,float)and math.isfinite(tr['wall_time_seconds'])and tr['wall_time_seconds']>=0 and type(tr['original_token_count'])is int and tr['original_token_count']>=0,'raw return exact numeric domains')
 if i:
  raw,_,_=original(E/f'persistent-string-promotion-gate-materialization-root-launch-v6/guard-poll-{i:03d}.json')
  need(same(call,raw)and set(call)=={'tool','arguments','tool_result','recorded_utc'}and call['tool']=='write_stdin'and call['arguments']['session_id']==70628 and call['arguments']['chars']=='','exact retained raw poll')
  instant=datetime.datetime.fromisoformat(call['recorded_utc']);need(instant.utcoffset()==datetime.timedelta(0)and(lasttime is None or lasttime<=instant),'real recorded poll chronology');lasttime=instant
 if i<6:need(tr.get('session_id')==70628 and 'exit_code'not in tr and tr['output']=='','all six preterminal returns remain running/empty')
 else:need(type(tr.get('exit_code'))is int and tr['exit_code']==1 and 'session_id'not in tr,'final actual terminal exit1')
need(collection['session_id']==70628 and collection['direct_tool_terminal_collected']is True and all(same(collection[k],returns[-1][k])for k in ('tool','arguments','tool_result')),'top terminal exact final poll')
need(lasttime<=datetime.datetime.fromisoformat(collection['recorded_utc']),'collection follows final poll')
joined=''.join(x['tool_result']['output']for x in returns);need(same(json.loads(joined),outcome)and outcome['outer_exit_code']==outcome['producer_exit_code']==1,'complete concatenated actual stdout equals failed outer outcome')
job={'actual_command_count':115,'all_command_receipts_listed':True,'collection':colref,'collection_schema':collection['schema'],'control_pids':controls,'exit_code':1,'launch_start':startref,'outcome':outref,'outcome_schema':outcome['schema'],'preservation':None,'receipt_refs':refs,'role':'ordinary_proof_or_audit','session_id':70628}
need(set(job)==set(prior['jobs'][0])and len(job)==13 and same(history['jobs'],prior['jobs']+[job]),'exact13-field eighth template and unchanged prior seven')
need(history['job_count']==8 and history['actual_session']==70628 and history['actual_exit_code']==1 and history['actual_tool_collection']==colref,'actual eighth failure history identity')
need(history['prior_history']==priorref and history['retained_prior_history']==priorcopy,'prior original and retained descriptors intact')
need(history['pending_preservation_for_job7']=={'path':str(C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json'),'sha256':None}and 'unresolved source-template field'in history['pending_preservation_semantics'],'preservation null explicitly unresolved; no future archive invented')
for k in ('complete_control_union_accepted','ordinary_jobs_added_for_metadata','fresh_current_absence_observed','current_process_absence_observed','execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete','usable_as_origin','whole_failed_generation_archived'):need(history[k]is False,'history remains source-only '+k)
need(history['root_control_union_acceptance_required']is True,'complete runtime union still requires later acceptance')
tree=ast.parse(source);main=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='main')
assign=next(n for n in main.body if isinstance(n,ast.Assign)and isinstance(n.targets[0],ast.Name)and n.targets[0].id=='history')
need(set(ast.literal_eval(k)for k in assign.value.keys)==set(history),'history closed field set matches source dictionary')
imports=[ast.unparse(n)for n in tree.body if isinstance(n,(ast.Import,ast.ImportFrom))]
need(imports==['import hashlib, json, os, stat','from pathlib import Path'],'source has only expected standard library imports')
need(not any(isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id in ('exec','eval','compile','__import__')for n in ast.walk(tree)),'assembler contains no dynamic target execution')
need('/proc'not in source.decode()and 'subprocess'not in source.decode(),'assembler no process scan or command dispatch')
readfn=next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='read');readtext=ast.get_source_segment(source.decode(),readfn)
need("p.is_relative_to(C) and p.suffix=='.json'"in readtext and '16*1024*1024'in readtext and '64*1024*1024'in readtext,'source bounded retained JSON policy unchanged')
need("with p.open('xb')"in source.decode(),'source publications exclusive')
result={'schema':'persistent_string_promotion_generation6_preservation_history_independent_metadata_review_v1','reviewer':'history_union_peer','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'metadata_review_passed':True,'blocking_findings':[],'scope':'Static source and complete finite retained-JSON derivation review only; no execution of assembler, native payload read, process scan or archive.',
 'history':ref(A/'history.json'),'assembler':ref(A/'assemble-v2.py'),'author_derivation_report':ref(A/'derivation-report.json'),'prior_independent_derivation_return':ref(H/'prior-control-derivation-tool-return.json'),
 'checked_files':dict(sorted(checked.items())),'check_count':len(checks),'checks':checks,'prior_job_count':7,'job_count':8,'new_receipt_count':115,'prior_leader_count':467,'leader_count':582,'prior_control_count':42,'control_count':47,'new_control_pids':controls,
 'actual_tool_chunks':chunks,'raw_start_and_all_six_polls_exact':True,'prior_seven_jobs_primitive_field_and_canonical_byte_equivalent':True,'prior_jobs_canonical_sha256':sha(prior_serial),'eighth_job_fields':sorted(job),'eighth_job_preservation_pending':True,
 'root_approved_599_cutoff_in_session':True,'cutoff_scope':'Four raw-observed per-task ancestors below shared599 plus receipt-derived producer132233. This metadata review does not accept a complete runtime control union.',
 'producer_raw_parent_edge_not_invented':True,'no_future_archive_job_invented':True,'complete_control_union_accepted':False,'current_process_absence_observed':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'whole_failed_generation_archived':False}
b=enc(result)
with(H/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review':{'path':str(H/'review.json'),'sha256':sha(b)},'checked_files':len(checked),'checks':len(checks),'metadata_review_passed':True,'jobs':8,'leaders':582,'controls':47,'full_port_complete':False},sort_keys=True))
