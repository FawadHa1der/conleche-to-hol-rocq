#!/usr/bin/env python3
"""Bounded failed-run metadata accountability; no proof payload reads or tools."""
import collections,datetime,hashlib,json,math,os,pathlib,re,shlex,stat
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';B=pathlib.Path('/workspace/.proof-native/linux-persistent-string-promotion-v7')
O=E/'persistent-string-promotion-generation7-failure-independent-v1';W=E/'persistent-string-promotion-gate-materialization-root-launch-v8';A=E/'persistent-string-promotion-actual-launch-v7'
F=B/'evidence/20261211T065155-52d073415e364464aa95e3f3012abf8b';LOG=pathlib.Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v7.log')
checked={};retained={};identities={};checks=[]
def check(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def ident(s):return tuple(getattr(s,'st_'+k)for k in ('mode','uid','gid','dev','ino','nlink','size','mtime_ns','ctime_ns'))
def enc(v):return (json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def strict(b):
 def pairs(rows):
  d={}
  for k,v in rows:
   if k in d:raise ValueError('duplicate JSON key '+k)
   d[k]=v
  return d
 return json.loads(b,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError(x)))
def raw(p,h=None,retain=True):
 p=pathlib.Path(p);s=p.lstat();check(p.resolve(strict=True)==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*1024**2,'bounded regular metadata '+str(p))
 check(p.is_relative_to(C)or p==LOG or(p.is_relative_to(B)and(p.suffix in ('.json','.jsonl')or p==F/'command.log')),'explicit metadata-only read domain '+str(p))
 b=p.read_bytes();check(ident(s)==ident(p.lstat()),'metadata identity stable '+str(p));d=hashlib.sha256(b).hexdigest()
 if h is not None:check(d==h,'exact metadata SHA '+str(p))
 checked[str(p)]=d;identities[str(p)]=ident(s)
 if retain and not p.is_relative_to(O):
  rel=pathlib.Path('cloud')/p.relative_to(C)if p.is_relative_to(C)else pathlib.Path('failed-build')/p.relative_to(B)if p.is_relative_to(B)else pathlib.Path('outer-log.log')
  dest=O/'retained'/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  if str(p)not in retained:
   if dest.exists():check(dest.read_bytes()==b,'preserved prior retained copy identical')
   else:dest.open('xb').write(b)
  retained[str(p)]={'path':str(dest),'sha256':d}
 return b
def obj(p,h=None,retain=True):return strict(raw(p,h,retain))
def utc(v):
 check(type(v)is str,'timestamp text');t=datetime.datetime.fromisoformat(v);check(t.utcoffset()==datetime.timedelta(0),'UTC timestamp');return t
def noaccept(v):check(v['proof_acceptance']is False and v['full_port_complete']is False,'primitive false acceptance flags')
def save(name,v):
 p=O/name;b=enc(v);p.open('xb').write(b);return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
candidate=obj(C/'persistent-string-promotion-launch-candidate-v7.json','183ed42735688f875bb58e58bc84b6473ce6462b536bc7f2eed061658be8d1f2')
plan=obj(candidate['plan']['path'],candidate['plan']['sha256']);pins=obj(candidate['pins']['path'],candidate['pins']['sha256'])
expected=obj(candidate['expected_request']['path'],candidate['expected_request']['sha256'])
template=obj(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42')
collection=obj(W/'guard-tool-terminal-collection.json','643ff19e23a3d5dbabba2bb15e5cba1459640848de09fa627b0acbc22be7968c')
check(set(collection)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split()),'complete eleven-field terminal collection')
check(type(collection['session_id'])is int and collection['session_id']==48634 and collection['direct_tool_terminal_collected']is True,'exact actual proof session48634')
noaccept(collection);start=collection['start'];polls=collection['collections'];check(set(start)=={'tool','arguments','tool_result'}and start['tool']=='exec_command','exact start wrapper')
check(start['tool_result']['session_id']==48634 and 'exit_code'not in start['tool_result']and start['tool_result']['chunk_id']=='9c7cf9','initial running session')
expected_argv=list(template['argv']);check(len(expected_argv)==9 and expected_argv[8]is None,'reviewed inert guard argv shape');expected_argv[8]='b3378934d15e47b1a3a881c94915362409e58158be1f51b859b5bd7496d17a5b'
check(shlex.split(start['arguments']['cmd'])==expected_argv and start['arguments']['workdir']==str(R),'exact reviewed source/hash/loader/gate dispatch')
check(len(polls)==4,'all four actual poll returns');chunks=['945b4f', '9a35e0', 'e98a5f', 'd92acb'];previous=None
for i,poll in enumerate(polls):
 check(set(poll)=={'tool','arguments','tool_result','recorded_utc'}and poll['tool']=='write_stdin','strict timestamped poll wrapper')
 check(type(poll['arguments']['session_id'])is int and poll['arguments']['session_id']==48634 and poll['arguments']['chars']=='','exact passive poll session')
 result=poll['tool_result'];check(result['chunk_id']==chunks[i],'exact ordered actual chunk');now=utc(poll['recorded_utc']);check(previous is None or previous<=now,'poll time order');previous=now
 if i<3:check(type(result['session_id'])is int and result['session_id']==48634 and 'exit_code'not in result and result['output']=='','nonterminal empty running poll')
 else:check(type(result['exit_code'])is int and result['exit_code']==1 and 'session_id'not in result,'primitive final exit one')
 side=obj(W/('guard-poll-%03d.json'%(i+1)));check(all(side[k]==poll[k]for k in ('tool','arguments','tool_result','recorded_utc')),'exact retained poll sidecar')
check(all(collection[k]==polls[-1][k]for k in ('tool','arguments','tool_result')),'top-level equals last raw terminal');check(previous<=utc(collection['recorded_utc']),'collection recorded after last poll')
side=obj(W/'guard-start.json');check(all(side[k]==start[k]for k in ('tool','arguments','tool_result')),'exact retained start sidecar')
outer=obj(A/'outer-outcome.json');launch=obj(A/'launch-start.json');preflight=obj(A/'preflight.json')
stdout=start['tool_result']['output']+''.join(x['tool_result']['output']for x in polls);check(strict(stdout)==outer and stdout.endswith('\n'),'complete captured stdout equals persisted failure outcome')
check(outer['status']=='producer_failed'and type(outer['outer_exit_code'])is int and outer['outer_exit_code']==1 and type(outer['producer_exit_code'])is int and outer['producer_exit_code']==1,'outer and producer failed terminal')
check(outer['command_argv']==candidate['command_argv']==preflight['command_argv'],'outer actual exact producer argv')
check(outer['root_gate_sha256']==launch['root_gate_sha256']==expected_argv[8]and outer['expected_request_sha256']==candidate['expected_request']['sha256'],'gate and expected request terminal linkage')
check(utc(launch['recorded_utc'])<=utc(outer['started_utc'])<=utc(outer['finished_utc'])<=utc(polls[-1]['recorded_utc']),'outer chronology')
noaccept(outer);noaccept(launch);noaccept(preflight)
request=obj(B/'request.json',candidate['expected_request']['sha256']);check(request==expected,'actual request exact frozen expected request')
identity=obj(B/'identity.json','afe9d975d84fbca15294ad7f096c124900fdf4fadb1b9b6a892246e3924c0aa3');noaccept(identity)
check(identity['driver_sha256']==candidate['producer']['sha256']and identity['plan_sha256']==candidate['plan']['sha256']and identity['source_pins_sha256']==candidate['pins']['sha256']and identity['request_sha256']==candidate['expected_request']['sha256'],'identity joins exact driver/plan/pins/request')
check(identity['partial_certificate_sha256']==candidate['baseline_partial_result']['sha256']and len(identity['reused_modules'])==577 and len(identity['compile_modules'])==117,'identity original583 and577/117 selection')
obj(B/'source-plan.json',candidate['plan']['sha256']);obj(B/'source-pins.json',candidate['pins']['sha256']);obj(B/'origin-index.json',identity['origin_index_sha256'])
result=obj(B/'partial-extension-result.json','d92fe342c826721785a5fa635a53e3ad0efa8615646eb7c98396cb0de7ece100');noaccept(result)
check(result['schema']=='rocq_partial_extension_result_v3'and result['status']=='not_passed'and 'exception'in result and 'recursive_kernel_checked'not in result and 'kernel_receipt'not in result,'honest persisted failed result without kernel acceptance')
check(result['driver_sha256']==identity['driver_sha256']and result['partial_certificate_sha256']==identity['partial_certificate_sha256']and result['resource_contract']==expected['resource_contract'],'failed result source/origin/policy binding')
dep=obj(B/'coqdep.json');adj=obj(B/'dependency-adjacency.json');order=dep['order'];check(set(order)==set(pins)and len(order)==694,'actual dependency sort names694');check(adj['imports']=={n:v['imports']for n,v in plan['modules'].items()},'retained adjacency metadata equals6675 planned edges')
markers={p.stem:obj(p,retain=False)for p in sorted((B/'compiled').glob('*.json'))};copies={p.stem:obj(p,retain=False)for p in sorted((B/'copies').glob('*.json'))}
check(set(markers)==set(order[:692])and len(markers)==692,'exact692-marker prefix of retained actual dependency order');check(order[692]=='AguaLArenaNameStringPromotionPreparation','exact next failed module')
reused={n for n,m in markers.items()if m['kind']=='reused_partial_certificate'};fresh={n for n,m in markers.items()if m['kind']=='compiled'}
check(len(reused)==577 and len(fresh)==115 and reused|fresh==set(markers)and not(reused&fresh),'exact577 reused115 successfulfresh markers');check(set(copies)==reused==set(identity['reused_modules']),'exact577 copy record set')
for n,m in markers.items():
 noaccept(m);check(m['module']==n and m['source_sha256']==pins[n],'marker exact source pin '+n)
 if n in reused:
  cp=copies[n];noaccept(cp);check(checked[str(B/'copies'/(n+'.json'))]==m['copy_receipt_sha256']and m['copy_receipt']==str(B/'copies'/(n+'.json')),'reused marker exact copy receipt '+n)
  check(cp['kind']=='partial_certified_object_byte_copy_not_compilation'and cp['partial_certificate']==candidate['baseline_partial_result']and cp['original_identity_sha256']==identity['original_identity_sha256'],'declared original583-only copy lineage '+n)
commands=result['commands'];check(len(commands)==118 and [x['label']for x in commands[:2]]==['coqdep_sort','coqdep_adjacency'],'exact118 current commands begin with two dependency passes')
fresh_order=[n for n in order if n not in reused];check([x['label']for x in commands[2:]]==['compile_'+n for n in fresh_order[:116]],'115 successfulfresh plus exactfailed compile sequence')
receiptpaths={str(p)for p in (B/'evidence').glob('*/receipt.json')};check(receiptpaths=={x['receipt']for x in commands}and len(receiptpaths)==118,'exact118 receipt file set')
declared_inputs={};declared_raw={};leaders=[];rows=[];receipts={}
for i,cmd in enumerate(commands):
 p=pathlib.Path(cmd['receipt']);check(p.parent.parent==B/'evidence','only current failed-generation receipts');v=obj(p,cmd['receipt_sha256']);receipts[str(p)]=v;noaccept(v)
 check(type(v['schema'])is int and v['schema']==1 and v['cwd']==str(B)and v['runner_sha256']=='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6','current frozen runner receipt')
 check(utc(outer['started_utc'])<=utc(v['started_utc'])<=utc(v['finished_utc'])<=utc(outer['finished_utc']),'receipt enclosed by outer run')
 if i<117:check(v['status']=='command_passed_not_proof_accepted'and type(v['exit_code'])is int and v['exit_code']==0,'prior current command primitive success')
 else:check(v['status']=='command_failed'and type(v['exit_code'])is int and v['exit_code']==1 and v['failure']=='RuntimeError: nonzero command exit','last current command exact nonzero syntax failure')
 if i>=2:
  n=cmd['label'][8:];check(v['command']==[request['prefix']+'/bin/coqc','-q','-R','.','ConLeche',n+'.v'],'exact current compile argv')
  if i<117:check(markers[n]['receipt']==str(p)and markers[n]['receipt_sha256']==cmd['receipt_sha256'],'fresh marker exact successful receipt')
 for path,d in v['inputs'].items():check(path not in declared_inputs or declared_inputs[path]==d,'consistent declared input pin');declared_inputs[path]=d
 check(set(v['evidence_files'])==({'admission.json','command.log','request.json','samples.jsonl','final-memory.json'}if i<117 else {'admission.json','command.log','request.json','samples.jsonl'}),'exact success-five or failure-four raw evidence set')
 for name,d in v['evidence_files'].items():
  check(name in ({'admission.json','command.log','request.json','samples.jsonl','final-memory.json'}if i<117 else {'admission.json','command.log','request.json','samples.jsonl'}),'closed raw receipt evidence names');path=str(p.parent/name);check(path not in declared_raw,'unique declared raw evidence path');declared_raw[path]=d
 leader=v['leader'];check(type(leader['pid'])is int and type(leader['start_ticks'])is int and leader['pid']>0 and leader['start_ticks']>0,'primitive recorded leader identity');leaders.append(leader)
 rows.append({'label':cmd['label'],'receipt':{'path':str(p),'sha256':cmd['receipt_sha256']},'retained_receipt':retained[str(p)],'status':v['status'],'exit_code':v['exit_code'],'leader':leader,'elapsed_seconds':v['elapsed_seconds'],'policy':v['policy'],'sampled_peak_group_rss_bytes':v['sampled_peak_group_rss_bytes'],'minimum_headroom_bytes':v['minimum_headroom_bytes'],'failure':v.get('failure'),'inputs':v['inputs'],'evidence_files':{str(p.parent/n):d for n,d in v['evidence_files'].items()}})
check(len({(v['pid'],v['start_ticks'])for v in leaders})==118,'exact118 unique new leader identities')
failure=receipts[str(F/'receipt.json')];check(checked[str(F/'receipt.json')]=='2d85ff82b6ecfe8543b27228fd4d639e0b4129975419a740cca6221ce8d1088d','exact failed receipt2d85')
check(failure['policy']==expected['resource_contract']['baseline_compile_policy']and 0<failure['elapsed_seconds']<1,'unchanged300second policy; prompt syntax failure')
check(failure['inputs'][str(B/'AguaLArenaNameStringPromotionPreparation.v')]==pins['AguaLArenaNameStringPromotionPreparation']=='a7debe5c5dd6c16bbbd344cb089bb72ce6bd52c17e6045a00dec6a70964f0f4e','failed command declared exact pinned Preparation source')
for name,d in failure['evidence_files'].items():raw(F/name,d)
check(raw(F/'command.log')==b'File "./AguaLArenaNameStringPromotionPreparation.v", line 121, characters 99-100:\nError: Syntax error: \'|\' or \']\' expected (in [or_and_intropattern]).\n\n','exact syntax error log')
samples=[strict(line)for line in raw(F/'samples.jsonl').splitlines()];check(len(samples)==6,'exact6 retained failure samples')
peak=max(sum(m['rss_bytes']for m in s['members'])for s in samples);head=min(s['memory']['effective_headroom_bytes']for s in samples)
check(peak==failure['sampled_peak_group_rss_bytes']==455593984 and head==failure['minimum_headroom_bytes']==27858124800,'independent failure sampled resource aggregates')
check(peak<failure['policy']['rss_cap_bytes']and head>failure['policy']['reserve_bytes'],'recorded failure does not cross RSS or headroom limits')
check('stop_action'not in failure,'no resource stop action on syntax failure')
outerlog=raw(LOG).decode();progress=re.findall(r'^(\d+)/694 ([A-Za-z0-9_]+): (compiled|reused_partial_certificate)$',outerlog,re.M)
check(len(progress)==692 and [int(x[0])for x in progress]==list(range(1,693))and [x[1]for x in progress]==order[:692],'complete692 progress lines agree with markers')
check('Partial-origin extension recursive audit completed'not in outerlog and 'compile_AguaLArenaNameStringPromotionPreparation failed:'in outerlog,'outer log records compiler failure without recursive success')
# Stat-only whole generation census; no source/object/glob payload is opened.
statrows=[];statident={};directories=0;total=0
for root,dirs,files in os.walk(B,followlinks=False):
 root=pathlib.Path(root);s=root.lstat();check(stat.S_ISDIR(s.st_mode)and not stat.S_ISLNK(s.st_mode),'generation real directory');directories+=1;statident[str(root)]=ident(s)
 statrows.append({'path':str(root),'kind':'directory','size_bytes':s.st_size})
 for name in sorted(files):
  p=root/name;s=p.lstat();check(stat.S_ISREG(s.st_mode)and not stat.S_ISLNK(s.st_mode),'generation ordinary file census');total+=s.st_size;statident[str(p)]=ident(s);statrows.append({'path':str(p),'kind':'file','size_bytes':s.st_size})
sources={p.stem for p in B.glob('*.v')};objects={p.stem for p in B.glob('*.vo')};check(sources==set(pins)and objects==set(markers),'stat-only source/object exact694/692 sets')
check(not(B/'AguaLArenaNameStringPromotionPreparation.vo').exists()and not(B/'compiled/AguaLArenaNameStringPromotionPreparation.json').exists(),'failed module has no object or successful marker')
history_path=E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json'
history=obj(history_path,'a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab')
gate=obj(E/'persistent-string-promotion-boundary-bindings-v7/root-one-shot-gate.json',expected_argv[8])
check(gate['post_disposition_history']=={'path':str(history_path),'sha256':checked[str(history_path)]},'actual consumed-gate metadata binds accepted history a7e8')
prior_leaders=preflight['root_scheduling_gate']['leaders'];prior_controls=history['all_known_control_pids']
check(len(history['jobs'])==11 and len(prior_leaders)==585 and len(prior_controls)==59,'accepted prior11/585/59 vector sizes')
check(preflight['root_scheduling_gate']['required_absent_pids']==prior_controls,'prior root control vector exact accepted history')
prior_sessions=[j['session_id']for j in history['jobs']];check(sum(x is None for x in prior_sessions)==1,'genuine historical null session retained')
observations={r['pid']:r for r in preflight['prior_group_scan']['observations']};ancestry=[];current=launch['launcher_pid']
for step in range(16):
 row=observations.get(current)
 check(row is not None and row['pid'] not in [r['pid']for r in ancestry],'finite recorded outer ancestry')
 ancestry.append(row)
 if row['ppid']==0:break
 current=row['ppid']
else:raise AssertionError('recorded ancestry too long')
check([r['pid']for r in ancestry]==[166347,166346,166345,166343,599],'exact observed outer task/service ancestry')
parents=sorted({x['ppid']for x in leaders});check(parents==[166363],'all118 leader records share exact producer parent')
new_controls=sorted([r['pid']for r in ancestry[:-1]]+parents)
all_controls=sorted(set(prior_controls)|set(new_controls));all_leaders=prior_leaders+leaders
check(len(all_leaders)==703 and len({(x['pid'],x['start_ticks'])for x in all_leaders})==703,'complete declared prior/new703 leader vector')
for p,old in identities.items():check(ident(pathlib.Path(p).lstat())==old,'final bounded metadata identity recheck')
for p,old in statident.items():check(ident(pathlib.Path(p).lstat())==old,'final stat-only generation identity recheck')
false={'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'usable_as_origin':False,'successful_endpoint_accepted':False,'kernel_audit_performed':False}
census=save('generation-stat-census.json',{'schema':'persistent_string_promotion_generation7_failed_stat_census_v1','root':str(B),'file_count':len(statrows)-directories,'directory_count_including_root':directories,'total_file_bytes':total,'rows':statrows,'content_hashing_performed':False,**false})
markers_report=save('marker-copy-metadata.json',{'schema':'persistent_string_promotion_generation7_failed_marker_copy_metadata_v1','marker_count':692,'copy_count':577,'kind_counts':{'compiled':115,'reused_partial_certificate':577},'checked_files':{str(B/folder/(n+'.json')):checked[str(B/folder/(n+'.json'))]for folder,values in [('compiled',markers),('copies',copies)]for n in values},'markers':{n:{'original_path':str(B/'compiled'/(n+'.json')),'sha256':checked[str(B/'compiled'/(n+'.json'))],'kind':m['kind'],'record':m}for n,m in markers.items()},'copies':{n:{'original_path':str(B/'copies'/(n+'.json')),'sha256':checked[str(B/'copies'/(n+'.json'))],'record':m}for n,m in copies.items()},'raw_marker_and_copy_bytes_retained_separately':False,'object_payloads_rehashed':False,**false})
receipts_report=save('receipt-metadata.json',{'schema':'persistent_string_promotion_generation7_failed_receipt_metadata_v1','receipt_count':118,'successful_command_count':117,'failed_command_count':1,'rows':rows,'new_recorded_leaders':leaders,'declared_input_refs':declared_inputs,'declared_raw_evidence_refs':declared_raw,'all_declared_inputs_or_raw_evidence_rehashed':False,'only_failed_raw_evidence_rehashed':True,**false})
history_report=save('history-control-metadata.json',{'schema':'persistent_string_promotion_generation7_failure_history_control_metadata_v1','accepted_prior_history':{'path':str(history_path),'sha256':checked[str(history_path)]},'retained_prior_history':retained[str(history_path)],'prior_jobs':history['jobs'],'prior_sessions':prior_sessions,'prior_leaders':prior_leaders,'prior_controls':prior_controls,'new_session':48634,'new_receipt_refs':[r['receipt']for r in rows],'new_leaders':leaders,'new_producer_parent_ids':parents,'recorded_launcher_ancestry':ancestry,'new_control_pids':new_controls,'all_recorded_leaders':all_leaders,'all_control_pids':all_controls,'job_count_with_new_failure':12,'leader_count':703,'control_count':len(all_controls),'control_boundary':'Four recorded outer task ancestors plus producer166363; excludes the explicitly retained persistent service599 row at ppid0. Root must approve this declared boundary before accepting a complete runtime control union.','current_process_absence_observed':False,'complete_control_union_accepted':False,**false})
summary={'schema':'persistent_string_promotion_generation7_failure_independent_checks_v1','checks_passed':len(checks),'checks':checks,'checked_files':dict(checked),'retained_copies':retained,'failed_generation':str(B),'actual_tool_session':48634,'actual_tool_terminal_exit_code':1,'actual_collection':{'path':str(W/'guard-tool-terminal-collection.json'),'sha256':checked[str(W/'guard-tool-terminal-collection.json')]},'failed_result':{'path':str(B/'partial-extension-result.json'),'sha256':checked[str(B/'partial-extension-result.json')]},'failed_receipt':{'path':str(F/'receipt.json'),'sha256':checked[str(F/'receipt.json')]},'failure_module':'AguaLArenaNameStringPromotionPreparation','failure_exit_code':1,'failure_elapsed_seconds':failure['elapsed_seconds'],'sampled_peak_group_rss_bytes':peak,'minimum_headroom_bytes':head,'sample_count':len(samples),'stop_action':failure.get('stop_action',[]),'counts':{'source_files':694,'object_files':692,'markers':692,'reused_markers':577,'fresh_markers':115,'copies':577,'current_receipts':118,'new_leaders':118},'generation_stat_census':census,'marker_copy_metadata':markers_report,'receipt_metadata':receipts_report,'history_control_metadata':history_report,'scope':'Authenticated failed run terminal and bounded metadata only. Source/object/glob payloads were not opened. Stat census does not authenticate payload contents. Original origin chain and prior history are not replayed. No process scan, compiler, kernel, HOL, archive worker or ordinary job was invoked. Complete archive and its independent audit remain required.','failure_accountability_review_passed':True,'blocking_findings':[],**false}
out=save('results.json',summary)
print(json.dumps({'checks_passed':len(checks),'checked_metadata_files':len(checked),'retained_copies':len(retained),'counts':summary['counts'],'generation_file_count':len(statrows)-directories,'generation_directory_count':directories,'generation_total_file_bytes':total,'declared_input_count':len(declared_inputs),'declared_raw_count':len(declared_raw),'results':out,'full_port_complete':False},sort_keys=True))
