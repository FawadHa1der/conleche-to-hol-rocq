"""Terminal, receipt and raw resource metadata only; never reads archives or declared payloads."""
import datetime,hashlib,json,math,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation7-preservation-terminal-independent-v1'
O=E/'persistent-string-promotion-generation7-preservation-actual-v1'
A=Path('/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1/20261211T071722-8c4d62c37e3444728f0df887fd12069a')
G6=E/'persistent-string-promotion-generation6-preservation-actual-v1'
checked={};sizes={};checks=[];copies={}
def ck(v,label):
 assert v,label
 checks.append(label)
def utc(v):
 assert type(v)is str
 t=datetime.datetime.fromisoformat(v);assert t.utcoffset()==datetime.timedelta(0);return t
def canonical(v):return json.dumps(v,sort_keys=True,separators=(',',':'),allow_nan=False)
def outer_encoding(v):return json.dumps(v,sort_keys=True,allow_nan=False)+'\n'
def read(p,d=None):
 p=Path(p);assert p.suffix in ('.json','.jsonl','.log')and (p.is_relative_to(C)or p.parent==A),p
 b=p.read_bytes();assert len(b)<=2*2**20,'bounded direct metadata only'
 s=hashlib.sha256(b).hexdigest();ck(d is None or d==s,'SHA '+str(p));checked[str(p)]=s;sizes[str(p)]=len(b);return b
def doc(p,d=None):return json.loads(read(p,d))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def save(p,v):
 b=(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
def flags(v):assert v['proof_acceptance']is False and v['full_port_complete']is False
rootpath=C/'persistent-string-promotion-generation7-preservation-root-source-review-v1.json'
root=doc(rootpath,'29d1eac89f426781d0d6c8f393865c339e80664394f4814a61cb0d1f722ca9ac')
collection=doc(O/'tool-terminal-collection.json','9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034')
outcome=doc(O/'outer-outcome.json','c8ef0fa9bb860a6cf3f2cfbe4e88990f03cdb0a11016480f08045f41ed7484e0')
receipt=doc(A/'receipt.json','82921bae04938c87375ab977d00f03480fe921afe40e1d13319c01d1161c91ad')
templatepath=E/'persistent-string-promotion-generation7-preservation-root-source-v1/command-template.json'
template=doc(templatepath,'85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9')
baseline=doc(G6/'tool-terminal-collection.json','5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd')
baseline_receipt=doc(G6/'retained-attempt/receipt.json','0f256052649ed82032bb07b883967eb8b310b474bcb523e5e067f21b7c6ca9f0524' if False else '0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524')
launch=doc(O/'launch-start.json')
ck(root['issuer']=='root'and root['source_review_passed']is True and root['actual_preservation_authorized_after_fresh_serial_admission']is True,'exact root source/admission authorization')
ck(root['checked_files'][str(templatepath)]==ref(templatepath)['sha256'],'root binds exact root command template')
ck(set(collection)==set(baseline)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'same exact G6 full11 collection envelope')
ck(collection['schema']==template['actual_tool_collection_schema']=='promotion_generation7_preservation_actual_tool_terminal_collection_v1','G7 fixed collection schema')
argv=list(template['argv']);ck(len(argv)==9 and argv[-1]is None,'exact9 root dispatch template');argv[-1]=ref(rootpath)['sha256']
start=collection['start'];ck(set(start)=={'tool','arguments','tool_result'}and start['tool']=='exec_command','raw initial exec shape')
ck(shlex.split(start['arguments']['cmd'])==argv,'exact shell argv matches independently pinned template')
ck(start['arguments']['workdir']==str(R)and start['arguments'].get('tty',False)is False and set(start['arguments'])<=set('cmd workdir max_output_tokens yield_time_ms tty'.split()),'fixed root dispatch options')
ck(all(type(start['arguments'][k])is int and start['arguments'][k]>0 for k in ('yield_time_ms','max_output_tokens')),'typed initial output/yield bounds')
ck(collection['session_id']==87576 and type(collection['session_id'])is int and collection['direct_tool_terminal_collected']is True,'exact actual session87576')
calls=[start,*collection['collections']];ck(len(calls)==3,'all3 actual start/poll/terminal calls')
out='';lasttime=None
for i,call in enumerate(calls):
 if i:
  assert set(call)=={'tool','arguments','tool_result','recorded_utc'}and call['tool']=='write_stdin'
  a=call['arguments'];assert set(a)<=set('session_id chars yield_time_ms max_output_tokens'.split())and a.get('chars','')==''
  assert type(a['session_id'])is int and a['session_id']==87576
  assert all(type(a[k])is int and a[k]>0 for k in ('yield_time_ms','max_output_tokens'))
  t=utc(call['recorded_utc']);assert lasttime is None or lasttime<=t;lasttime=t
 r=call['tool_result'];assert set(r)<=set('chunk_id wall_time_seconds exit_code original_token_count output session_id'.split())
 assert set('chunk_id wall_time_seconds original_token_count output'.split())<=set(r)
 assert type(r['chunk_id'])is str and r['chunk_id']and type(r['output'])is str
 assert type(r['wall_time_seconds'])in (int,float)and math.isfinite(r['wall_time_seconds'])and r['wall_time_seconds']>=0
 assert type(r['original_token_count'])is int and r['original_token_count']>=0
 if i<2:assert 'exit_code'not in r and type(r['session_id'])is int and r['session_id']==87576
 else:assert 'session_id'not in r and type(r['exit_code'])is int and r['exit_code']==0
 out+=r['output']
ck([c['tool_result']['chunk_id']for c in calls]==['c4b467','8c90a4','9565ee'],'exact fixed actual raw chunk vector')
ck(all(canonical(collection[k])==canonical(calls[-1][k])for k in ('tool','arguments','tool_result'))and lasttime<=utc(collection['recorded_utc']),'top terminal exactly final timed return')
ck(out==outer_encoding(outcome),'exact default-spaced sorted JSON stdout plus newline (not compact)')
ck(out!=canonical(outcome)+'\n','compact encoding not substituted for actual stdout')
ck(outcome['schema']==template['outer_outcome_schema']=='promotion_generation7_preservation_outer_outcome_v1'and outcome['status']==outcome['runner_status']=='command_passed_not_proof_accepted','successful command-only outer status')
ck(type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0 and outcome['usable_as_origin']is False,'outer primitive0/no origin acceptance')
ck(outcome['attempt']==str(A)and outcome['receipt_sha256']==ref(A/'receipt.json')['sha256'],'outer exact native attempt/receipt identity')
ck(set(receipt)==set(baseline_receipt),'closed successful receipt field set equals G6 baseline')
ck(receipt['schema']==1 and receipt['scope']=='command execution evidence only'and receipt['status']=='command_passed_not_proof_accepted','receipt scope not proof acceptance')
ck(type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None and 'stop_action'not in receipt,'receipt success without failure or stop action')
ck(receipt['policy']==baseline_receipt['policy'],'unchanged600s/2GiB/7GiB/0.1s policy and warnings')
ck(root['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600},'root unchanged shared-lock policy')
ck(receipt['command']==outcome['command_argv']and len(receipt['command'])==7 and receipt['command'][:4]==argv[:4],'exact7 worker dispatch and isolated interpreter flags')
ck(receipt['command'][4]==argv[4]and receipt['command'][5:]==[root['worker']['path'],root['worker']['sha256']],'same exact source loader and root-pinned worker')
ck(argv[5:8]==[root['launcher']['path'],root['launcher']['sha256'],str(rootpath)],'exact source-pinned root launcher')
ck(receipt['cwd']==str(R)and receipt['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'and receipt['executable']==baseline_receipt['executable'],'fixed cwd/runner/interpreter identity metadata')
ck(all(receipt['inputs'].get(r['path'])==r['sha256']for r in (root['worker'],root['launcher'],ref(rootpath))),'receipt declarations bind worker/launcher/root review; no inputs dereferenced')
ck(len(receipt['inputs'])==3218,'exact3218 declared input metadata count')
evidence=receipt['evidence_files'];ck(set(evidence)=={'admission.json','command.log','final-memory.json','request.json','samples.jsonl'},'exact5 raw evidence files')
for n,d in evidence.items():read(A/n,d)
request=doc(A/'request.json');admission=doc(A/'admission.json');final=doc(A/'final-memory.json')
for k in ('command','cwd','executable','expected_outputs','inputs','policy','runner_sha256','schema','scope','started_utc','proof_acceptance','full_port_complete'):
 ck(request[k]==receipt[k],'initial request/receipt exact '+k)
ck(request['status']=='not_started'and request['exit_code']is None and request['failure']is None,'initial request did not invent execution')
outputs=[str(E/'persistent-string-promotion-failure-v7'/n)for n in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
ck(receipt['expected_outputs']==outputs and set(receipt['outputs'])==set(outputs),'four declared output paths only; no output opened')
log=read(A/'command.log');worker_stdout=json.loads(log)
ck(set(worker_stdout)=={'manifest','manifest_sha256','archive','members'}and log==(json.dumps(worker_stdout,allow_nan=False)+'\n').encode(),'exact worker stdout default encoding, declaration only')
ck(worker_stdout['manifest']==outputs[3]and worker_stdout['manifest_sha256']==receipt['outputs'][outputs[3]]and worker_stdout['archive']['path']==outputs[2]and worker_stdout['archive']['sha256']==receipt['outputs'][outputs[2]],'worker stdout/receipt output declarations agree without reading outputs')
ck(launch['root_review_sha256']==ref(rootpath)['sha256']and launch['launcher_pid']==receipt['leader']['ppid']==170838,'launch/receipt immediate parent identity only')
leader=receipt['leader'];ck(set(leader)==set('pid pgrp ppid rss_bytes start_ticks state'.split())and leader['pid']==leader['pgrp']==170841 and leader['start_ticks']==6284786,'exact receipt leader170841 identity')
samples_raw=read(A/'samples.jsonl');samples=[json.loads(line)for line in samples_raw.splitlines()]
ck(len(samples)==118,'all118 raw sampling rows')
memory_rows=[admission,*[s['memory']for s in samples],final]
headrooms=[];events=[]
for memory in memory_rows:
 assert set(memory)==set('cgroups effective_headroom_bytes host_available_bytes host_total_bytes scope utc'.split())
 assert type(memory['host_total_bytes'])is int and type(memory['host_available_bytes'])is int and 0<=memory['host_available_bytes']<=memory['host_total_bytes']
 candidates=[memory['host_available_bytes']]
 for cg in memory['cgroups']:
  assert set(cg)=={'events','limits_bytes','path','usage_bytes'}and type(cg['usage_bytes'])is int and cg['usage_bytes']>=0
  for value in cg['limits_bytes'].values():
   if value is not None:assert type(value)is int and value>=0;candidates.append(value-cg['usage_bytes'])
  assert all(type(v)is int and v>=0 for v in cg['events'].values());events.append(cg['events'])
 assert memory['effective_headroom_bytes']==min(candidates)
 headrooms.append(memory['effective_headroom_bytes'])
ck(True,'all120 raw memory records recompute visible effective headroom')
ck(all(all(v.get(k,0)==0 for k in ('oom','oom_kill','oom_group_kill'))for v in events),'recorded OOM counters zero throughout')
ck(admission['effective_headroom_bytes']>=2*2**30+7*2**30,'recorded admission headroom covers RSS cap plus reserve')
peak=0;previous=-1;previous_time=utc(admission['utc'])
for sample in samples:
 assert set(sample)=={'elapsed_seconds','members','memory'}
 elapsed=sample['elapsed_seconds'];assert type(elapsed)in (int,float)and math.isfinite(elapsed)and previous<=elapsed<=receipt['elapsed_seconds'];previous=elapsed
 now=utc(sample['memory']['utc']);assert previous_time<=now;previous_time=now
 assert type(sample['members'])is list
 seen=set();rss=0
 for m in sample['members']:
  assert set(m)==set('pid pgrp ppid rss_bytes start_ticks state'.split())and m['pgrp']==170841 and m['pid']not in seen;seen.add(m['pid'])
  assert all(type(m[k])is int and m[k]>=0 for k in ('pid','pgrp','ppid','rss_bytes','start_ticks'))
  if m['pid']==leader['pid']:assert m['start_ticks']==leader['start_ticks']and m['ppid']==leader['ppid']
  rss+=m['rss_bytes']
 assert rss<=receipt['policy']['rss_cap_bytes']and sample['memory']['effective_headroom_bytes']>=receipt['policy']['reserve_bytes']
 peak=max(peak,rss)
ck(True,'all118 process-group rows consistent with fixed leader and resource limits')
ck(peak==receipt['sampled_peak_group_rss_bytes']==124727296,'sample-derived exact peak RSS')
ck(min(headrooms)==receipt['minimum_headroom_bytes']==31000846336,'raw-memory-derived exact minimum headroom')
ck(receipt['elapsed_seconds']==12.691097427996283 and 0<receipt['elapsed_seconds']<600,'exact elapsed metadata below unchanged wall cap')
ck(receipt['children_peak_rss_kib']==122188 and receipt['children_peak_scope']=='Linux cumulative child rusage for this runner process','separate cumulative child-rusage metadata retained')
times=[root['recorded_utc'],launch['recorded_utc'],outcome['started_utc'],receipt['started_utc'],admission['utc'],samples[0]['memory']['utc'],samples[-1]['memory']['utc'],final['utc'],receipt['finished_utc'],outcome['finished_utc'],collection['recorded_utc']]
ck(all(utc(a)<=utc(b)for a,b in zip(times,times[1:])),'retained authorization/start/admission/sample/finish/terminal chronology')
for item in (root,collection,outcome,receipt,request,launch):flags(item)
ck(True,'all joined proof/full flags remain false')
small=[O/'tool-terminal-collection.json',O/'outer-outcome.json',O/'launch-start.json',*[A/n for n in ('receipt.json','request.json','admission.json','final-memory.json','samples.jsonl','command.log')]]
for p in small:
 raw=read(p);dest=H/'retained'/('attempt'if p.parent==A else 'actual')/p.name;dest.parent.mkdir(parents=True,exist_ok=True)
 with dest.open('xb')as f:f.write(raw)
 assert hashlib.sha256(dest.read_bytes()).hexdigest()==checked[str(p)]
 copies[str(p)]={'original':{'path':str(p),'sha256':checked[str(p)],'bytes':len(raw)},'retained':{'path':str(dest),'sha256':checked[str(p)],'bytes':len(raw)}}
checked[str(Path(__file__))]=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
record={'schema':'persistent_string_promotion_generation7_preservation_terminal_resource_independent_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','terminal_receipt_resource_review_passed':True,'blocking_findings':[],'checked_files':dict(sorted(checked.items())),'retained_copies':dict(sorted(copies.items())),'check_count':len(checks),'checks':checks,'tool_terminal_collection':ref(O/'tool-terminal-collection.json'),'root_source_review':ref(rootpath),'receipt':ref(A/'receipt.json'),'actual_session':87576,'actual_chunks':['c4b467','8c90a4','9565ee'],'actual_terminal_exit_code':0,'receipt_exit_code':0,'stdout_encoding':'Exact json.dumps(outcome,sort_keys=True) with default spaces plus newline; not compact normalization.','elapsed_seconds':receipt['elapsed_seconds'],'sample_count':len(samples),'raw_memory_record_count':len(memory_rows),'sampled_peak_group_rss_bytes':peak,'minimum_headroom_bytes':min(headrooms),'leader':leader,'declared_input_count':len(receipt['inputs']),'declared_output_count':len(outputs),'worker_stdout_declarations':worker_stdout,'scope':'Retained actual terminal/receipt/raw-resource metadata only, using exact G6 envelope and receipt-policy baseline. Complete G7 full11 start/poll/terminal sequence and exact stdout bytes verified; sampled resource summaries recomputed from raw recorded rows. Declared input/output maps were not dereferenced; no archive, inventories, worker report, native source/object payload, process scan or runner/runtime entrypoint was read/executed. Worker stdout archive/member fields are preserved declarations only, not independent archive validation. Parent handles whole-generation inventories, worker report, archive digest and control ancestry. No fresh/current resource or process observation is claimed.','independent_archive_hash_performed':False,'independent_archive_decode_performed':False,'archive_bytes_read':False,'declared_payload_maps_dereferenced':False,'process_scan_performed':False,'runtime_entrypoints_executed':False,'whole_generation_preservation_accepted':False,'usable_as_origin':False,'proof_acceptance':False,'full_port_complete':False,'execution_authorization':False}
rr=save(H/'review.json',record)
print(json.dumps({'review':rr,'checks':len(checks),'checked_files':len(checked),'retained_small_files':len(copies),'terminal_receipt_resource_review_passed':True,'full_port_complete':False},sort_keys=True))

