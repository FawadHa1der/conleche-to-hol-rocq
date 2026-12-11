"""Assemble a source-only13-job prefix from immutable metadata, never issue a gate."""
import ast,copy,datetime,hashlib,json,re,shlex,stat,sys
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=Path(__file__).parent;O=E/'persistent-string-promotion-generation7-preservation-actual-v1';D=E/'persistent-string-promotion-failure-v7';I=E/'persistent-string-promotion-generation7-post-archive-history-independent-v1';P=E/'persistent-string-promotion-generation7-preservation-metadata-v1';checked={};checks=[]
FLAGS={'execution_authorization':False,'compiler_launch_authorized':False,'current_process_absence_observed':False,'archive_payload_read_or_decoded':False,'proof_acceptance':False,'usable_as_origin':False,'full_port_complete':False}
def need(v,m):
 if not v:raise ValueError(m)
 checks.append(m)
def pairs(items):
 d={}
 for k,v in items:
  if k in d:raise ValueError('duplicate JSON key')
  d[k]=v
 return d
def read(p,h=None):
 p=Path(p);s=p.lstat();need(p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20,'bounded canonical retained metadata '+str(p));b=p.read_bytes();t=p.lstat();need((s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(t.st_dev,t.st_ino,t.st_size,t.st_mtime_ns,t.st_ctime_ns),'stable metadata '+str(p));d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'exact metadata pin '+str(p));need(str(p)not in checked or checked[str(p)]==d,'consistent metadata pin '+str(p));checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h),object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in()).throw(ValueError('nonfinite JSON')))
def ref(p,h=None):read(p,h);return{'path':str(p),'sha256':checked[str(p)]}
def fromref(r):return doc(r['path'],r['sha256'])
def encoded(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def save(n,v):
 b=encoded(v);need(len(b)<=16*2**20,'bounded source metadata output '+n)
 with(H/n).open('xb')as f:f.write(b)
 return ref(H/n)
def utc(v):
 need(type(v)is str,'timestamp text');t=datetime.datetime.fromisoformat(v.replace('Z','+00:00'));need(t.tzinfo is not None and t.utcoffset()==datetime.timedelta(0),'UTC timestamp');return t

def main():
 need(len(sys.argv)==2 and re.fullmatch('[0-9a-f]{64}',sys.argv[1])is not None,'one concrete final preservation root SHA')
 for n in('history.json','vectors.json','context.json','derivation-report.json','partial-admission-status.json'):need(not(H/n).exists(),'fresh output '+n)
 refs={
 'prior_compact':ref(P/'history.json','56566dd43f85e499d9bb44e37ea2f07f806629eff70ae96fed65fe7a0241b0cd'),
 'prior_root_history':ref(E/'persistent-string-promotion-boundary-bindings-v7/post-disposition-history.json','a7e86a942bd95309e02c330f6e582288865d738ddcb340b30abd840887b01dab'),
 'independent_vectors':ref(I/'vectors.json','eab4aa794e1340df96831d2801506a53731a2876bc2f0494370f092e26c4aad9'),
 'independent_vector_review':ref(I/'review.json','b06961a7ae14524d28edda0402d05371b636f82db6e1cc19f2d3a2358a0dfe57'),
 'collection':ref(O/'tool-terminal-collection.json','9f70f030d380889cf8619ab8b7e0da7d75363db92cba6378cbb200e528eca034'),
 'launch_start':ref(O/'launch-start.json','7aefa9b8053cbf844173176626cbf1b54ca1b94f782af3ecbb226af440bc4186'),
 'preflight':ref(O/'preflight.json','f6826fb643abfde31c990c0de591df62cc846bdf741f4dcbd4be8a271f03d14d'),
 'group_absence':ref(O/'group-absence.json','63d30b054d849f0f85ea9f26c0e19bf87359e358f69a87e7a93c92a3429fe694'),
 'outcome':ref(O/'outer-outcome.json','c8ef0fa9bb860a6cf3f2cfbe4e88990f03cdb0a11016480f08045f41ed7484e0'),
 'retained_receipt':ref(O/'retained-attempt/receipt.json','82921bae04938c87375ab977d00f03480fe921afe40e1d13319c01d1161c91ad'),
 'manifest':ref(D/'archive-manifest.json','f94208a8a8c48a1c6ab5bd6cca0433a5056aa3ea99e52b9082beb189143fe081'),
 'root_actual':ref(C/'persistent-string-promotion-generation7-preservation-root-actual-review-v1.json','95a285b056af9e6e75697e90dc233f6505328175cd26d5f46ea6c40f6aabd7e2'),
 'final_preservation':ref(C/'persistent-string-promotion-generation7-failure-preservation-root-disposition-v1.json',sys.argv[1]),
 'command_template':ref(E/'persistent-string-promotion-generation7-preservation-root-source-v1/command-template.json','85c69ab92a684198eb4508bad9fae1d8c700ccd21b60568b7f4373f1f676abb9')}
 docs={k:fromref(v)for k,v in refs.items()};prior=docs['prior_compact'];base=docs['prior_root_history'];v=docs['independent_vectors'];co=docs['collection'];start=docs['launch_start'];pre=docs['preflight'];out=docs['outcome'];receipt=docs['retained_receipt'];manifest=docs['manifest'];root=docs['root_actual'];final=docs['final_preservation']
 need(len(prior['jobs'])==12 and prior['jobs'][:11]==base['jobs']and len(base['jobs'])==11,'all eleven previously root-prepared jobs preserved')
 need(prior['jobs'][11]['session_id']==48634 and prior['jobs'][11]['preservation']is None and prior['jobs'][3]['session_id']is None,'exact failed twelfth job and genuine old null session')
 need(v['prior_leaders']==prior['leaders']and v['prior_controls']==prior['required_absent_pids']and len(v['prior_leaders'])==703 and len(v['prior_controls'])==64,'exact703/64 prefix vectors')
 need(docs['independent_vector_review']['metadata_derivation_passed']is True and docs['independent_vector_review']['blocking_findings']==[],'independent vector derivation passed')
 need(pre['required_absent_pids']==prior['required_absent_pids']and pre['group_absence']==docs['group_absence'],'recorded preflight joins exact prior controls/scan metadata')
 need(v['recorded_launcher_ancestry']==pre['launcher_observed_ancestry']and [{k:value for k,value in row.items()if k!='raw_stat'}for row in pre['launcher_observed_ancestry']]==v['recorded_launcher_ancestry_reparsed'],'all recorded ancestry rows preserved')
 parser=read(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f');nodes=[n for n in ast.parse(parser).body if isinstance(n,ast.FunctionDef)and n.name in('require','integer','parse_proc_stat')];need(len(nodes)==3,'exact pure retained-stat parser');ns={'re':re};exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-retained-stat-parser>','exec',dont_inherit=True,optimize=0),ns)
 ancestry=pre['launcher_observed_ancestry']
 for row in ancestry:need(ns['parse_proc_stat'](row['raw_stat'],row['pid'])==row,'raw recorded ancestry identity')
 need([(x['pid'],x['ppid'])for x in ancestry]==[(170838,170837),(170837,170836),(170836,170834),(170834,599),(599,0)],'exact recorded task chain to599 cutoff')
 need(start['launcher_pid']==170838 and receipt['leader']==v['new_leaders'][0]and len(v['new_leaders'])==1,'actual one worker leader and recorded launcher')
 leader=receipt['leader'];need(leader=={'pid':170841,'ppid':170838,'pgrp':170841,'rss_bytes':0,'start_ticks':6284786,'state':'R'},'exact archive leader identity')
 newcontrols=sorted({x['pid']for x in ancestry[:-1]}|{leader['ppid']});need(newcontrols==v['new_controls']==[170834,170836,170837,170838]and 599 not in newcontrols,'derived below-service controls plus receipt parent')
 need(v['leaders']==prior['leaders']+[leader]and len(v['leaders'])==704 and v['controls']==sorted(set(prior['required_absent_pids'])|set(newcontrols))and len(v['controls'])==68,'exact ordered704/68 extension')
 # Exact actual dispatch spelling, narrowly bound to this immutable87576 collection.
 template=docs['command_template'];argv=list(template['argv']);need(len(argv)==9 and argv[-1]is None,'reviewed nine-argument root source template');argv[-1]=start['root_review_sha256'];root_source_ref=ref(argv[-2],argv[-1]);refs['archive_source_root']=root_source_ref
 q=lambda x:"'"+x.replace("'","'\\''")+"'"
 need(co['schema']=='promotion_generation7_preservation_actual_tool_terminal_collection_v1'and type(co['session_id'])is int and co['session_id']==87576,'exact actual87576 collection')
 need(set(co)==set('schema recorded_utc session_id tool arguments tool_result start collections direct_tool_terminal_collected proof_acceptance full_port_complete'.split())and co['direct_tool_terminal_collected']is True,'complete eleven-field collection')
 need(set(co['start'])=={'tool','arguments','tool_result'}and co['start']['tool']=='exec_command','preserve actual untimed start wrapper')
 need(co['start']['arguments']['cmd']==' '.join(q(x)for x in argv)and shlex.split(co['start']['arguments']['cmd'])==argv,'exact every-token singlequote encoding AND reviewed argv equality')
 need(co['start']['arguments']['workdir']==str(R)and co['start']['arguments'].get('tty',False)is False,'actual selected workdir and non-TTY')
 calls=[co['start'],*co['collections']];need([x['tool_result']['chunk_id']for x in calls]==['c4b467','8c90a4','9565ee'],'all three actual returns retained')
 previous=None;output=''
 for index,call in enumerate(calls):
  if index:
   need(set(call)=={'tool','arguments','tool_result','recorded_utc'}and call['tool']=='write_stdin'and call['arguments']['session_id']==87576 and call['arguments'].get('chars','')=='','exact passive actual poll wrapper');t=utc(call['recorded_utc']);need(previous is None or previous<=t,'recorded poll chronology');previous=t
  result=call['tool_result'];output+=result['output'];need(type(result['chunk_id'])is str and type(result['output'])is str and type(result['original_token_count'])is int and result['original_token_count']>=0,'actual tool result types')
  if index<len(calls)-1:need(type(result.get('session_id'))is int and result['session_id']==87576 and 'exit_code'not in result,'nonterminal actual session')
  else:need(type(result.get('exit_code'))is int and result['exit_code']==0 and 'session_id'not in result,'actual terminal primitive zero')
 need(all(co[k]==calls[-1][k]for k in('tool','arguments','tool_result'))and previous<=utc(co['recorded_utc']),'top terminal equals final return with recorded chronology')
 need(output==json.dumps(out,sort_keys=True,allow_nan=False)+'\n','full captured stdout equals actual default-separator outcome')
 need(out['schema']=='promotion_generation7_preservation_outer_outcome_v1'and out['status']==receipt['status']=='command_passed_not_proof_accepted'and type(out['outer_exit_code'])is int and out['outer_exit_code']==0 and type(receipt['exit_code'])is int and receipt['exit_code']==0,'successful actual archive command only')
 need(out['receipt_sha256']==refs['retained_receipt']['sha256']and out['command_argv']==pre['command_argv']and out['attempt'].startswith('/workspace/.proof-native/persistent-string-promotion-generation7-preservation-jobs-v1/'),'actual receipt/output linkage')
 original_receipt={'path':out['attempt']+'/receipt.json','sha256':out['receipt_sha256']}
 need(manifest['outer_session']==48634 and manifest['retained_history']==refs['prior_compact']and manifest['whole_generation_preserved']is True and manifest['originals_unchanged']is True,'reviewed worker archive metadata joins failed generation')
 need(root['issuer']=='root'and root['actual_tool_session']==87576 and type(root['actual_terminal_exit_code'])is int and root['actual_terminal_exit_code']==0 and root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['archive_manifest_sha256']==refs['manifest']['sha256']and root['archive']==manifest['archive'],'root actual acceptance chain')
 need(root['checked_files'].get(refs['collection']['path'])==refs['collection']['sha256']and root['checked_files'].get(refs['manifest']['path'])==refs['manifest']['sha256'],'root actual exact source collection and manifest pins')
 need(set(final)==set('schema issuer recorded_utc failed_session failed_collection whole_generation_manifest independent_review preserved_by_sessions whole_generation_preserved originals_unchanged usable_as_origin proof_acceptance full_port_complete'.split()),'exact final preservation thirteen fields')
 need(final['schema']=='persistent_string_promotion_later_failure_preservation_v7'and final['issuer']=='root'and final['failed_session']==48634 and final['failed_collection']==prior['jobs'][11]['collection']and final['whole_generation_manifest']==refs['manifest']and final['preserved_by_sessions']==[87576]and final['whole_generation_preserved']is True and final['originals_unchanged']is True,'final root preservation matches exact failed/new archive sessions')
 peerref=final['independent_review'];need(peerref['path']==str(C/'persistent-string-promotion-generation7-preservation-independent-actual-review-v1.json'),'exact independent actual review path');peer=fromref(peerref);refs['independent_actual']=peerref
 need(peer['schema']=='persistent_string_promotion_later_failure_preservation_review_v7'and peer['blocking_findings']==[]and peer['whole_generation_manifest']==refs['manifest']and peer['whole_generation_preserved']is True and peer['originals_unchanged']is True and peer['failed_collection']==prior['jobs'][11]['collection']and refs['collection']in peer['preservation_collections'],'independent actual archive review joins')
 need(peer['checked_files'].get(refs['root_actual']['path'])==refs['root_actual']['sha256'],'independent review binds actual root review')
 for label,record in [('collection',co),('rootactual',root),('finalpreservation',final),('peerpreservation',peer)]:need(record['proof_acceptance']is False and record['full_port_complete']is False,'no proof/full acceptance '+label)
 jobs=copy.deepcopy(prior['jobs']);jobs[11]['preservation']=refs['final_preservation'];job={'role':'whole_failed_generation_preservation','session_id':87576,'exit_code':0,'actual_command_count':1,'all_command_receipts_listed':True,'collection':refs['collection'],'collection_schema':co['schema'],'launch_start':refs['launch_start'],'outcome':refs['outcome'],'outcome_schema':out['schema'],'control_pids':newcontrols,'receipt_refs':[original_receipt],'preservation':None};need(len(job)==13,'standard thirteen-field archive job');jobs.append(job)
 need(jobs[:11]==prior['jobs'][:11]and{**jobs[11],'preservation':None}==prior['jobs'][11]and len(jobs)==13 and jobs[3]['session_id']is None,'only new failed-preservation binding plus archive job changed')
 need(sum(j['actual_command_count']for j in jobs)==470 and len(v['leaders'])-470==234,'470listed commands plus234 baseline leaders')
 hist={'schema':'persistent_string_promotion_completed_prefix_with_direct_linux_job_v1','issuer':'source_candidate','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'root_disposition':base['root_disposition'],'all_jobs_since_disposition_listed':False,'all_command_receipts_listed':True,'jobs':jobs,'all_known_control_pids':v['controls'],'proof_acceptance':False,'full_port_complete':False}
 href=save('history.json',hist)
 protocol=ref(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/direct-job-protocol.json','fdcc90a22267da0f28e0ca41ec86b4b44002497ad0106aeb343e72912e2d342b');refs['direct_job_protocol']=protocol
 vectors={'schema':'persistent_string_promotion_thirteen_completed_job_prefix_vectors_v1','history':href,'leaders':v['leaders'],'required_absent_pids':v['controls'],'counts':{'earlier_baseline_leaders_outside_listed_jobs':234,'full_controls':68,'full_leaders':704,'listed_job_receipts':470},'previous_vector_support':refs['prior_compact'],'independent_archive_vectors':refs['independent_vectors'],'archive_recorded_ancestry':ancestry,'archive_task_controls':newcontrols,'root_ancestry_observation':refs['preflight'],'complete_for_future_admission':False,'current_absence_observed':False,**FLAGS}
 vref=save('vectors.json',vectors)
 status=save('partial-admission-status.json',{'schema':'persistent_string_promotion_completed_prefix_partial_admission_status_v1','source_only':True,'history':href,'vectors':vref,'included_completed_job_count':13,'included_sessions':[j['session_id']for j in jobs],'direct_job_protocol':protocol,'mandatory_for_any_interpretation_of_history':True,'all_intervening_or_subsequent_jobs_claimed_complete':False,'complete_for_future_admission':False,'current_absence_observed':False,'root_history_issued':False,'root_review_and_admission_pending':True,'runtime_history_validator_must_accept':False,'runtime_refusal_reasons':['source_candidate issuer','false all_jobs_since_disposition_listed','fresh physical binding/capture/absence/gate remain separate root actions'],'candidate_diagnostic46293_terminal_incorporated':True,'archive87576_terminal_incorporated':True,'new_failed_job_preservation_bound_to_final_root':True,'no_hypothetical_future_job_or_session':True,'scope':'Thirteen observed completed jobs in a bounded source prefix. No live subsequent-job census, fresh absence, root history issuance or physical binding is claimed.',**FLAGS})
 context=save('context.json',{'schema':'persistent_string_promotion_generation7_completed_history_prefix_context_v1','input_refs':refs,'history':href,'vectors':vref,'status':status,'mandatory_partial_admission_status':status,'direct_job_protocol':protocol,'complete_for_future_admission':False,'root_history_issued':False,'canonical_source_modified':False,'process_scan_or_lock_used':False,'proof_tools_or_diagnostic_launched':False,'copied_input_and_runtime_binary_maps_dereferenced':False,'old11_jobs_field_equivalent':True,'old12th_job_only_preservation_changed':True,'actual13th_archive_job_added':True,'raw_actual_collection_unchanged':True,'exact87576_command_encoding_validated_without_normalization':True,'no_prepared_future_history_hash_claimed':True,'baseline_leader_count':234,'listed_command_count':470,'proof_acceptance':False,'full_port_complete':False,**FLAGS})
 report=save('derivation-report.json',{'schema':'persistent_string_promotion_generation7_completed_history_prefix_derivation_v1','checks_passed':len(checks),'checks':checks,'checked_source_and_retained_metadata':dict(sorted(checked.items())),'history':href,'context':context,'job_count':13,'leaders':704,'controls':68,'prior_null_session_preserved':True,'exact_failed_preservation_root_bound':True,**FLAGS})
 print(json.dumps({'history':href,'vectors':vref,'context':context,'status':status,'report':report,'checks_passed':len(checks),'read_metadata_files':len(checked),'job_count':13,'leaders':704,'controls':68,**FLAGS},sort_keys=True))
if __name__=='__main__':main()
