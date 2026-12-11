"""Independent completed-prefix review: bounded retained metadata only."""
import ast,copy,datetime,hashlib,json,math,pathlib,shlex,stat,types
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';OWN=pathlib.Path(__file__).parent
H=E/'persistent-string-promotion-generation7-completed-history-prefix-v1';O=E/'persistent-string-promotion-generation7-preservation-actual-v1'
checked={};checks=[]
def need(v,m):
 if not v:raise AssertionError(m)
 checks.append(m)
def raw(p,h=None):
 p=pathlib.Path(p);s=p.lstat();need(p.is_absolute()and p.is_relative_to(C)and p.resolve(strict=True)==p and p.suffix in('.json','.py')and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded retained source/metadata path '+str(p))
 b=p.read_bytes();t=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns),'stable retained metadata identity')
 d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'exact metadata SHA '+str(p));need(str(p)not in checked or checked[str(p)]==d,'consistent selected digest');checked[str(p)]=d;return b
def doc(p,h=None):
 def pairs(rows):
  d={}
  for k,v in rows:
   if k in d:raise ValueError('duplicate key')
   d[k]=v
  return d
 return json.loads(raw(p,h),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite JSON')))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def load(d):
 need(set(d)=={'path','sha256'},'closed metadata descriptor');return doc(d['path'],d['sha256'])
def flag(d):need(d['proof_acceptance']is False and d['full_port_complete']is False,'proof and full completion remain false')
def utc(v):
 t=datetime.datetime.fromisoformat(v);need(t.utcoffset()==datetime.timedelta(0),'UTC timestamp');return t

source=raw(H/'assemble-history-v3.py','c4414361ffe1bbd6bd2663227e97497d38b52da1d12e7309b7646e9240374f09').decode()
h=doc(H/'history.json','ca3a3e78aeed9f9671a38960ca34c1e8c4f5455c1eb7a43d1dfe0dde36fc32e5')
v=doc(H/'vectors.json','4bd2207bab32d35e28e47b6a5f96233cf98148705deeaf7a2a6f6fb4d7055525')
status=doc(H/'partial-admission-status.json','a09557ab1491be8109bddd6e02db73a66fba39f2241800faa73a78a2a1b943e5')
context=doc(H/'context.json','96268c327b77672ab36132c2e6d60b41a2c96ed8c1ec42b8b68c403c711d5a30')
derivation=doc(H/'derivation-report.json','1e250a8fec7821bc1831278ffb57add5af97c29195410123834b5f70d2f6199d')
generated=doc(H/'generation-tool-return.json','efe7aea61ff540af6a823119affe4b2f92fa1081336f9bc001926829b2dad9aa')
need(generated['chunk_id']=='11dfc4'and type(generated['exit_code'])is int and generated['exit_code']==0,'exact source assembly completed')
summary=json.loads(generated['output']);need(summary['history']==ref(H/'history.json')and summary['report']==ref(H/'derivation-report.json')and summary['job_count']==13 and summary['leaders']==704 and summary['controls']==68,'actual assembly output binds exact artifacts')
# Pin the preserved source revisions and refusal, without executing any assembler.
for p in sorted(H.iterdir()):
 if p.is_file()and p.suffix in('.py','.json')and p.name not in('manifest.json','freeze.json'):raw(p)
failure=doc(H/'assembly-attempt01-tool-return.json');need(failure['chunk_id']=='949c5b'and failure['exit_code']==1,'original failed assembly attempt retained')
tree=ast.parse(source);imports={alias.name for n in tree.body if isinstance(n,ast.Import)for alias in n.names}
need(imports=={'ast','copy','datetime','hashlib','json','re','shlex','stat','sys'},'assembler imports only reviewed source/metadata modules')
functions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
need(set(functions)=={'need','pairs','read','doc','ref','fromref','encoded','save','utc','main'},'closed ten-definition assembler interface')
readsrc=ast.get_source_segment(source,functions['read']);savesrc=ast.get_source_segment(source,functions['save'])
need('s.st_size<=16*2**20' in readsrc and 'p.is_relative_to(C)'in readsrc and "open('xb')"in savesrc,'finite canonical metadata reads and exclusive source output writes')
execs=[n for n in ast.walk(tree)if isinstance(n,ast.Call)and isinstance(n.func,ast.Name)and n.func.id=='exec']
need(len(execs)==1 and "('require','integer','parse_proc_stat')"in source and "'<pure-retained-stat-parser>'"in source,'only execution is the explicitly selected pure retained-stat parser')
need("for n in('history.json','vectors.json','context.json','derivation-report.json','partial-admission-status.json')"in source and "not(H/n).exists()"in source,'exclusive known five-file output interface')

refs=context['input_refs'];docs={k:load(d)for k,d in refs.items()}
need(set(refs)=={'prior_compact','prior_root_history','independent_vectors','independent_vector_review','collection','launch_start','preflight','group_absence','outcome','retained_receipt','manifest','root_actual','final_preservation','command_template','archive_source_root','independent_actual','direct_job_protocol'},'closed seventeen-source metadata interface')
parser=E/'launch-persistent-string-promotion-actual-v9.py'
expectedmap={d['path']:d['sha256']for d in refs.values()}
expectedmap.update({str(H/n):checked[str(H/n)]for n in('history.json','vectors.json','context.json','partial-admission-status.json')})
expectedmap[str(parser)]='c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'
need(derivation['checked_source_and_retained_metadata']==expectedmap and len(expectedmap)==22,'exact complete declared metadata input/output map; no native payload map traversal')
for p,digest in expectedmap.items():raw(p,digest)
base=docs['prior_root_history'];prior=docs['prior_compact'];pre=docs['preflight'];start=docs['launch_start'];receipt=docs['retained_receipt'];out=docs['outcome'];co=docs['collection'];final=docs['final_preservation'];peer=docs['independent_actual'];root=docs['root_actual'];manifest=docs['manifest']
need(refs['prior_root_history']['sha256']=='a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'and refs['prior_compact']['sha256']=='56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd','exact prepared eleven and retained twelve-job bases')
need(len(base['jobs'])==11 and len(prior['jobs'])==12 and prior['jobs'][:11]==base['jobs']==h['jobs'][:11],'first eleven job objects unchanged from actual prepared history')
need(set(h)==set(base)and len(h)==10 and h['schema']=='persistent_string_promotion_completed_prefix_with_direct_linux_job_v1'and h['root_disposition']==base['root_disposition'],'closed history interface and original root disposition')
need(h['issuer']=='source_candidate'and h['all_jobs_since_disposition_listed']is False and h['all_command_receipts_listed']is True,'candidate authority and incomplete future admission explicit')
sessions=[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293,48634,87576]
need([j['session_id']for j in h['jobs']]==sessions and len(h['jobs'])==13,'exact ordered thirteen sessions including genuine null')
need(h['jobs'][3]==prior['jobs'][3]and h['jobs'][3]['session_id']is None and h['jobs'][3]['exit_code']==1 and len(h['jobs'][3]['receipt_refs'])==1,'genuine null failed job preserved')
expectedfailed=copy.deepcopy(prior['jobs'][11]);need(expectedfailed['preservation']is None,'prior failed job preservation unresolved');expectedfailed['preservation']=refs['final_preservation']
need(h['jobs'][11]==expectedfailed and h['jobs'][11]['session_id']==48634,'failed twelfth job changes only final preservation descriptor')
need(refs['final_preservation']['sha256']=='792d7bbcaca3536377628d7caf4ca5400697560f35e1760e07b6c143d08511da'and refs['independent_actual']['sha256']=='a9b6f0d2cf19f246c9e3ba9bbff20e9f1b8208861af7f3c1ef682a6d1c6fc1e1','final root preservation and independent actual peer exact')
need(len(final)==13 and final['schema']=='persistent_string_promotion_later_failure_preservation_v7'and final['issuer']=='root'and final['failed_session']==48634 and final['failed_collection']==expectedfailed['collection']and final['preserved_by_sessions']==[87576]and final['independent_review']==refs['independent_actual'],'closed final root preservation failure/archive joins')
need(final['whole_generation_manifest']==peer['whole_generation_manifest']==refs['manifest']and final['whole_generation_preserved']is True and final['originals_unchanged']is True and final['usable_as_origin']is False,'accepted preservation is not proof origin')
need(peer['blocking_findings']==[]and peer['failed_collection']==expectedfailed['collection']and peer['preservation_collections']==[refs['collection']]and peer['checked_files'].get(refs['root_actual']['path'])==refs['root_actual']['sha256'],'independent actual peer joins complete terminal and root evidence')
need(root['actual_tool_session']==87576 and root['actual_terminal_exit_code']==0 and root['archive']==manifest['archive']and peer['checked_files'].get(manifest['archive']['path'])==manifest['archive']['sha256'],'separately accepted archive digest declaration; archive not opened here')
need(manifest['retained_history']==refs['prior_compact']and manifest['outer_session']==48634,'archive binds exact prior failed history')

# Independently derive new vectors from retained receipt/ancestry records.
seed=load(prior['prior_vector_support']);receiptmeta=load(prior['failure_receipt_metadata'])
need(seed['jobs']==base['jobs']and len(seed['leaders'])==585 and len(seed['control_pids'])==59,'recorded eleven-job baseline vectors match actual prepared jobs')
ordered=[]
for index,row in enumerate(receiptmeta['rows']):
 rr=load(row['retained_receipt']);need(rr['leader']==row['leader']and rr['status']==row['status']and rr['exit_code']==row['exit_code'],'retained failed-generation receipt equality '+str(index));ordered.append(rr['leader'])
 need(expectedfailed['receipt_refs'][index]==row['receipt']and row['receipt']['sha256']==row['retained_receipt']['sha256'],'ordered original receipt descriptor retained '+str(index))
 if index==117:need(rr['status']=='command_failed'and rr['exit_code']==1 and 'stop_action'not in rr,'exact syntax failure has no stop_action key')
 else:need(rr['status']=='command_passed_not_proof_accepted'and rr['exit_code']==0,'successful command remains nonproof')
need(len(ordered)==118 and prior['leaders']==seed['leaders']+ordered and prior['new_leaders']==ordered,'118 ordered retained leaders extend585 to703')
failedpre=load(prior['retained_preflight']);failedrows=failedpre['prior_group_scan']['launcher_observed_ancestry'] if 'launcher_observed_ancestry'in failedpre.get('prior_group_scan',{})else prior['recorded_launcher_ancestry']
need(prior['new_controls']==[166343,166345,166346,166347,166363]and all(r['ppid']==166363 for r in ordered),'exact failed task controls and recorded producer parent')
need(prior['required_absent_pids']==sorted(set(seed['control_pids'])|set(prior['new_controls']))and len(prior['required_absent_pids'])==64,'exact64-control failed-job extension')
rows=pre['launcher_observed_ancestry'];need([(r['pid'],r['ppid'])for r in rows]==[(170838,170837),(170837,170836),(170836,170834),(170834,599),(599,0)],'exact archive task ancestry to persistent service boundary')
for r in rows:
 tail=r['raw_stat'][r['raw_stat'].rfind(')')+2:].split();need(int(r['raw_stat'].split(' ',1)[0])==r['pid']and tail[0]==r['state']and int(tail[1])==r['ppid']and int(tail[2])==r['pgrp']and int(tail[19])==r['start_ticks'],'independently reparsed raw archive ancestry identity')
controls=sorted(r['pid']for r in rows[:-1]);need(controls==[170834,170836,170837,170838]and receipt['leader']['ppid']==start['launcher_pid']==170838,'exact four archive controls excluding599')
need(receipt['leader']=={'pgrp':170841,'pid':170841,'ppid':170838,'rss_bytes':0,'start_ticks':6284786,'state':'R'},'exact actual archive leader identity')
leaders=prior['leaders']+[receipt['leader']];allcontrols=sorted(set(prior['required_absent_pids'])|set(controls))
need(v['leaders']==leaders and len(leaders)==704 and len({(x['pid'],x['start_ticks'])for x in leaders})==704,'ordered704 distinct leader identities')
need(v['required_absent_pids']==h['all_known_control_pids']==allcontrols and len(allcontrols)==68 and 599 not in allcontrols,'exact68 task-control union')
need(v['archive_recorded_ancestry']==rows and v['archive_task_controls']==controls and v['root_ancestry_observation']==refs['preflight'],'exact ancestry preserved in selected vectors')
need(pre['required_absent_pids']==prior['required_absent_pids']and pre['group_absence']==docs['group_absence'],'recorded old launch observation only, no fresh absence')

archive={'role':'whole_failed_generation_preservation','session_id':87576,'exit_code':0,'actual_command_count':1,'all_command_receipts_listed':True,'collection':refs['collection'],'collection_schema':co['schema'],'launch_start':refs['launch_start'],'outcome':refs['outcome'],'outcome_schema':out['schema'],'control_pids':controls,'receipt_refs':[{'path':str(pathlib.Path(out['attempt'])/'receipt.json'),'sha256':out['receipt_sha256']}],'preservation':None}
need(h['jobs'][12]==archive and len(archive)==13,'exact sole appended standard archive job')
need(archive['receipt_refs'][0]['sha256']==refs['retained_receipt']['sha256']and receipt['exit_code']==out['outer_exit_code']==0 and receipt['status']==out['status']=='command_passed_not_proof_accepted','one retained actual archive receipt and successful nonproof terminal')
need(all(j['actual_command_count']==len(j['receipt_refs'])and j['all_command_receipts_listed']is True for j in h['jobs']),'every listed job exact command/receipt count')
need(sum(len(j['receipt_refs'])for j in h['jobs'])==470 and len(seed['leaders'])-sum(len(j['receipt_refs'])for j in base['jobs'])==234 and 470+234==704,'470 listed receipts plus234 earlier baseline leaders')
need(v['counts']=={'earlier_baseline_leaders_outside_listed_jobs':234,'full_controls':68,'full_leaders':704,'listed_job_receipts':470},'closed exact vector count interface')

# Preserve the existing pure strict terminal checker. Only87576 uses its exact
# observed all-token command spelling, in a separate isolated namespace.
baseline=E/'persistent-string-promotion-generation6-completed-history-prefix-independent-v1/review.py'
bsrc=raw(baseline,'72351c9a0e084d04e761632e5967a0d74da056b19503b7bf19fc0f3b32e6f056').decode();terminal=next(n for n in ast.parse(bsrc).body if isinstance(n,ast.FunctionDef)and n.name=='terminal')
ns={'need':need,'flag':flag,'utc':utc,'datetime':datetime,'math':math,'json':json,'R':R,'shlex':shlex};exec(compile(ast.Module(body=[terminal],type_ignores=[]),'<unchanged pure terminal checker>','exec'),ns)
failedco=load(expectedfailed['collection']);failedout=load(expectedfailed['outcome']);template=doc(E/'persistent-string-promotion-recovery-gate-source-v12/guard-command-template.json','c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42');failedargv=list(template['argv']);failedargv[-1]=failedout['root_gate_sha256']
ns['terminal'](failedco,48634,1,['9c7cf9','945b4f','9a35e0','e98a5f','d92acb'],failedargv,failedout)
argv=list(docs['command_template']['argv']);need(len(argv)==9 and argv[-1]is None and argv[-2]==refs['archive_source_root']['path'],'exact archive nine-argument source template');argv[-1]=refs['archive_source_root']['sha256']
def quoted(values):
 need(values==argv,'only exact87576 reviewed argv uses encoding adapter');return ' '.join("'"+x.replace("'","'\\''")+"'"for x in values)
need(co['session_id']==87576 and shlex.split(co['start']['arguments']['cmd'])==argv and co['start']['arguments']['cmd']==quoted(argv),'actual87576 exact all-token spelling plus reviewed argv equality')
ans=dict(ns);ans['shlex']=types.SimpleNamespace(join=quoted);exec(compile(ast.Module(body=[terminal],type_ignores=[]),'<exact87576 encoding-only adapter>','exec'),ans)
ans['terminal'](co,87576,0,['c4b467','8c90a4','9565ee'],argv,out)
need(''.join(x['tool_result']['output']for x in[co['start'],*co['collections']])==json.dumps(out,sort_keys=True,allow_nan=False)+'\n','exact default-spaced sorted stdout; raw terminal unmodified')
for filename,call in zip(('tool-start-return.json','tool-poll001-return.json','tool-poll002-return.json'),[co['start'],*co['collections']]):need(doc(O/filename)==call,'exact retained archive raw wrapper '+filename)

need(status['history']==context['history']==v['history']==ref(H/'history.json')and status['vectors']==context['vectors']==ref(H/'vectors.json')and context['status']==context['mandatory_partial_admission_status']==ref(H/'partial-admission-status.json'),'mandatory history/vector/status hash closure')
need(status['included_sessions']==sessions and status['included_completed_job_count']==13 and status['mandatory_for_any_interpretation_of_history']is True and status['root_review_and_admission_pending']is True,'thirteen-job candidate status is mandatory and pending')
need(status['direct_job_protocol']==context['direct_job_protocol']==refs['direct_job_protocol']and refs['direct_job_protocol']['sha256']=='fdcc90a22267da0f28e0ca41ec86b4b44002497ad0106aeb343e72912e2d342b','unchanged exact direct diagnostics protocol descriptor')
for key in('complete_for_future_admission','current_absence_observed','execution_authorization','root_history_issued','runtime_history_validator_must_accept','all_intervening_or_subsequent_jobs_claimed_complete','compiler_launch_authorized'):
 need(status[key]is False,'false future/runtime authority '+key)
for d in(h,v,status,context,derivation,final,peer,root,co,failedco,receipt):flag(d)
need(context['copied_input_and_runtime_binary_maps_dereferenced']is False and context['process_scan_or_lock_used']is False and context['proof_tools_or_diagnostic_launched']is False,'author scope has no operational/payload action')
raw(__file__)
report={'schema':'persistent_string_promotion_generation7_completed_history_prefix_independent_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'v11_source_resume','history':ref(H/'history.json'),'mandatory_status':ref(H/'partial-admission-status.json'),'vectors':ref(H/'vectors.json'),'context':ref(H/'context.json'),'assembler':ref(H/'assemble-history-v3.py'),'source_metadata_review_passed':True,'blocking_findings':[],'thirteen_completed_jobs_internally_complete':True,'included_sessions':sessions,'leader_count':704,'control_count':68,'listed_receipt_count':470,'earlier_baseline_leader_count':234,'old11_jobs_unchanged':True,'failed_job_only_preservation_changed':True,'exact87576_all_token_command_encoding_verified':True,'complete_for_future_admission':False,'current_absence_observed':False,'root_history_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'native_payloads_read':False,'archive_bytes_read':False,'runtime_validation_performed':False,'scope':'Independently reconstructed immutable completed13 prefix, retained118 receipt leaders and recorded control ancestry, exact full11 failed/archive terminals, final preservation and mandatory false admission status. Old eleven jobs remain field-identical. Declared native/binary/source maps are not traversed; no process scan, archive decode/hash, lock, proof or compiler operation. Actual archive digest acceptance is an existing separately issued metadata reference. This source prefix is not a future complete history or runtime admission.','check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'proof_acceptance':False,'full_port_complete':False}
with(OWN/'review.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'check_count':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
