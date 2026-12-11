"""Build an inert nine-completed-job prefix from authenticated metadata only."""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
import shlex
from pathlib import Path

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v1'
O=E/'persistent-string-promotion-generation6-preservation-actual-v1'
FILES={
 'prior':(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json','f4ff46595461716b672b384ed4ebd099d2f0425e1ada183411a64e0c637f477f'),
 'eight':(E/'persistent-string-promotion-generation6-preservation-metadata-v1/history.json','73f6559974fd324808a39b9f75dd4e75b4dfb28eb815b9b6eab8c33eed70831a'),
 'failure_preservation':(C/'persistent-string-promotion-generation6-failure-preservation-root-disposition-v1.json','03328d58931aa11aad7a1477426df833215faf304b636b71bf4098808de8fa1c'),
 'archive_root':(C/'persistent-string-promotion-generation6-preservation-root-actual-review-v1.json','563ecd8e55fd038c4b3a535178bfd225ee84935c0b84e14fc14518a9e7fed92c'),
 'archive_peer':(C/'persistent-string-promotion-generation6-preservation-independent-actual-review-v1.json','d7c29b653d67285e6e2a54a31b660f00629198b5d4b063b44f265eb0fdeb85d2'),
 'archive_collection':(O/'tool-terminal-collection.json','5b45a79f193e9004ea888d973f28757480c5c4839f92c9636e9c4083f3fa22dd'),
 'archive_start':(O/'launch-start.json','bdc58b894832848ac164950afb4c1b5b41f61e43a7a5ee5b16a0e0f47c451f98'),
 'archive_outcome':(O/'outer-outcome.json','ffdda52095399e6ba76d46381c79c619f9a99cb8c807b08cd2f3640d549d2552'),
 'archive_preflight':(O/'preflight.json','6eabe54c105d830fd88178a73e10e519441bd600e4777de27ae3d64e5237e26e'),
 'archive_template':(E/'persistent-string-promotion-generation6-preservation-root-source-v1/command-template.json','622cc4058f5355dd5b8b78c948b1cc53b4c0366ec7fb554c48aa49f9b0e71edf'),
 'terminal_source':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'failed_terminal_source':(E/'persistent-string-promotion-generation6-preservation-source-v1/worker.py','c084bc4c351a5d40c9636f7d4819e43b936b464b4877ae0b4e8420fe01de9b28'),
 'stat_parser_source':(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'),
 'failed_template':(E/'persistent-string-promotion-recovery-gate-source-v11/guard-command-template.json','9ba19598bf58b01a1821e2e7848db6d96f6cdd03a782589e48074c811920ed1b'),
}
checked={};sizes={};checks=[]


def check(name,value):
    if not value:raise ValueError(name)
    checks.append(name)


def digest(raw):return hashlib.sha256(raw).hexdigest()


def encode(value):return(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()


def canonical(value):return json.dumps(value,sort_keys=True,separators=(',',':'),allow_nan=False)


def descriptor(path,sha):return{'path':str(path),'sha256':sha}


def known(key):return descriptor(*FILES[key])


def read(ref):
    path=Path(ref['path'])
    check('bounded repository metadata path '+path.name,path.is_absolute()and path.is_relative_to(C)and path.resolve(strict=True)==path and not path.is_symlink())
    raw=path.read_bytes();check('authenticated metadata '+path.name,len(raw)<=16*1024**2 and digest(raw)==ref['sha256'])
    checked[str(path)]=ref['sha256'];sizes[str(path)]=len(raw);return raw


def doc(ref):return json.loads(read(ref))


def save(name,value):
    raw=encode(value);path=H/name
    with path.open('xb')as stream:stream.write(raw)
    return descriptor(path,digest(raw))


def pure_functions(source,names,scope,label):
    nodes=[node for node in ast.parse(source).body if isinstance(node,ast.FunctionDef)and node.name in names]
    check('closed pure helper set '+label,{node.name for node in nodes}==set(names)and len(nodes)==len(names))
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-'+label+'>','exec',dont_inherit=True,optimize=0),scope)
    return scope


def main():
    prior=doc(known('prior'));eight=doc(known('eight'));final=doc(known('failure_preservation'))
    root=doc(known('archive_root'));peer=doc(known('archive_peer'))
    keys=set('all_command_receipts_listed all_jobs_since_disposition_listed all_known_control_pids full_port_complete issuer jobs proof_acceptance recorded_utc root_disposition schema'.split())
    jobkeys=set('actual_command_count all_command_receipts_listed collection collection_schema control_pids exit_code launch_start outcome outcome_schema preservation receipt_refs role session_id'.split())
    check('exact accepted ten-key prior schema',set(prior)==keys and prior['schema']=='persistent_string_promotion_post_disposition_history_v7'and prior['issuer']=='root')
    check('accepted prior seven rows preserved',len(prior['jobs'])==7 and canonical(eight['jobs'][:7])==canonical(prior['jobs']))
    check('genuine null-session row remains one-receipt job',prior['jobs'][3]['session_id']is None and prior['jobs'][3]['actual_command_count']==1 and len(prior['jobs'][3]['receipt_refs'])==1)
    check('all prior job fields exact',all(set(job)==jobkeys for job in prior['jobs']))
    check('seven prior jobs contain233 receipts',sum(len(job['receipt_refs'])for job in prior['jobs'])==233)
    pf=doc(eight['prior_preflight'])
    check('accepted full prior leader vector authenticated by preflight',eight['prior_leaders']==pf['root_scheduling_gate']['leaders']and len(eight['prior_leaders'])==467)
    check('accepted full prior control vector',eight['prior_controls']==prior['all_known_control_pids']==pf['root_scheduling_gate']['required_absent_pids']and len(eight['prior_controls'])==42)
    check('full582 predecessor vector independent of eight-job receipt count',eight['leaders']==eight['prior_leaders']+eight['new_leaders']and len(eight['new_leaders'])==115 and len(eight['leaders'])==582)
    check('exact47 predecessor controls',len(eight['required_absent_pids'])==47 and eight['required_absent_pids']==sorted(set(eight['prior_controls'])|set(eight['new_controls'])))
    check('final root accepts only failed70628 preservation',final['schema']=='persistent_string_promotion_later_failure_preservation_v7'and final['issuer']=='root'and final['failed_session']==70628 and final['preserved_by_sessions']==[20696]and final['whole_generation_preserved']is True and final['originals_unchanged']is True)
    check('root binds exact independent actual review',final['independent_review']==known('archive_peer'))
    check('peer joins same failed collection and whole manifest',peer['blocking_findings']==[]and peer['failed_collection']==final['failed_collection']and peer['whole_generation_manifest']==final['whole_generation_manifest']and peer['whole_generation_preserved']is True and peer['originals_unchanged']is True)
    check('root actual archive manifest matches final acceptance',root['archive_manifest_sha256']==final['whole_generation_manifest']['sha256']and root['actual_tool_session']==20696 and root['actual_terminal_exit_code']==0 and root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['whole_failed_generation_preserved']is True)
    for label,value in [('prior',prior),('eight',eight),('final',final),('archive_root',root),('archive_peer',peer)]:
        check(label+' proof/full flags false',value['proof_acceptance']is False and value['full_port_complete']is False)
    failed=copy.deepcopy(eight['jobs'][7])
    check('exact failed70628 pending row selected',len(eight['jobs'])==8 and failed['session_id']==70628 and failed['preservation']is None and failed['actual_command_count']==115 and len(failed['receipt_refs'])==115 and failed['exit_code']==1 and failed['collection']==final['failed_collection'])
    failed['preservation']=known('failure_preservation')
    compare=copy.deepcopy(failed);compare['preservation']=None
    check('failed row changes only accepted preservation descriptor',canonical(compare)==canonical(eight['jobs'][7]))
    failed_collection=doc(failed['collection']);failed_outcome=doc(failed['outcome']);failed_template=doc(known('failed_template'))
    failed_source=read(known('failed_terminal_source')).decode();failed_ast=ast.parse(failed_source)
    order=next(node.value.func.value.value.split()for node in failed_ast.body if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id=='OUTCOME_ORDER')
    helpers={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_failed_collection'}
    scope={'json':json,'math':math,'datetime':datetime,'re':re,'shlex':shlex,'ROOT':R,'OUTCOME_ORDER':order}
    pure_functions(failed_source,helpers,scope,'failed-terminal')
    failed_argv=list(failed_template['argv']);check('fixed failed guard path',failed_argv[-1]is None and failed_argv[-2]==failed_outcome['root_gate_path']);failed_argv[-1]=failed_outcome['root_gate_sha256']
    scope['validate_failed_collection'](failed_collection,failed_argv,failed_outcome)
    check('exact failed70628 seven timed returns',[x['tool_result']['chunk_id']for x in [failed_collection['start'],*failed_collection['collections']]]==['fcfa63','56550b','3783ba','f9ae8f','a367fe','53318d','8aa122']and failed_collection['session_id']==70628)

    collection=doc(known('archive_collection'));start=doc(known('archive_start'));outcome=doc(known('archive_outcome'));archive_pf=doc(known('archive_preflight'));template=doc(known('archive_template'))
    check('peer explicitly binds complete archive collection',peer['preservation_collections']==[known('archive_collection')])
    argv=list(template['argv']);check('closed archive root template',len(argv)==9 and argv[-1]is None);argv[-1]=start['root_review_sha256']
    terminal_source=read(known('terminal_source')).decode();terminal_tree=ast.parse(terminal_source)
    terminal_node=next(node for node in terminal_tree.body if isinstance(node,ast.FunctionDef)and node.name=='validate_collection')
    selected=ast.get_source_segment(terminal_source,terminal_node)
    substitutions={'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1':'promotion_generation6_preservation_actual_tool_terminal_collection_v1',"canon(outcome) + '\\n'":"json.dumps(outcome,sort_keys=True,allow_nan=False) + '\\n'"}
    for old,new in substitutions.items():check('exact root-reviewed adapter occurrence '+old,selected.count(old)==1);selected=selected.replace(old,new)
    scope2={'json':json,'math':math,'datetime':datetime,'re':re,'shlex':shlex,'ROOT':str(R)}
    pure_functions(terminal_source,{'require','canon','same','strict_json','integer','utc','no_acceptance'},scope2,'archive-terminal-base')
    exec(compile(selected,'<same-generation6-schema-stdout-adapter>','exec',dont_inherit=True,optimize=0),scope2)
    scope2['validate_collection'](collection,argv,outcome)
    check('exact timed three-call successful20696',[x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==['b61bf2','656fe3','27611d']and collection['session_id']==20696)
    check('archive persisted status and root outcome schema',outcome['schema']==template['outer_outcome_schema']=='promotion_generation6_preservation_outer_outcome_v1'and outcome['status']==outcome['runner_status']=='command_passed_not_proof_accepted'and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0)
    original_receipt=str(Path(outcome['attempt'])/'receipt.json');receipt_ref=descriptor(original_receipt,outcome['receipt_sha256'])
    retained_receipt=root['retained_attempt_files'][original_receipt]
    check('archive receipt retained under repository with exact original digest',retained_receipt['sha256']==receipt_ref['sha256']=='0f256052649ed82032bb07b883967eb8b310b474523e5e067f21b7c6ca9f0524')
    receipt=doc(retained_receipt)
    check('one archive receipt success and exact leader',receipt['status']=='command_passed_not_proof_accepted'and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None and receipt['leader']==root['new_worker_leader'])
    check('archive leader138483 and observed launcher parent',receipt['leader']['pid']==receipt['leader']['pgrp']==138483 and receipt['leader']['ppid']==start['launcher_pid']==138480)
    check('archive command joins outcome and preflight',receipt['command']==outcome['command_argv']==archive_pf['command_argv'])
    check('archive policy remains600s2GiB7GiB sharedlock',receipt['policy']['timeout_seconds']==600 and receipt['policy']['rss_cap_bytes']==2*2**30 and receipt['policy']['reserve_bytes']==7*2**30 and archive_pf['policy']=={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600})
    parser_source=read(known('stat_parser_source'))
    parser=pure_functions(parser_source,{'require','integer','parse_proc_stat'},{'re':re},'retained-stat-parser')
    ancestry=archive_pf['launcher_observed_ancestry']
    check('complete retained archive ancestry',[(row['pid'],row['ppid'])for row in ancestry]==[(138480,138479),(138479,138478),(138478,138476),(138476,599),(599,0)])
    for row in ancestry:check('exact raw archive ancestry '+str(row['pid']),parser['parse_proc_stat'](row['raw_stat'],row['pid'])==row)
    check('root actual control rows exclude only retained service599',root['new_control_rows']==ancestry[:-1])
    new_controls=sorted(row['pid']for row in root['new_control_rows'])
    check('exact four archive controls',new_controls==[138476,138478,138479,138480])
    archive_job={'actual_command_count':1,'all_command_receipts_listed':True,'collection':known('archive_collection'),
        'collection_schema':collection['schema'],'control_pids':new_controls,'exit_code':0,'launch_start':known('archive_start'),
        'outcome':known('archive_outcome'),'outcome_schema':outcome['schema'],'preservation':None,
        'receipt_refs':[receipt_ref],'role':'whole_failed_generation_preservation','session_id':20696}
    check('new archive row retains closed13-field job schema',set(archive_job)==jobkeys)
    jobs=copy.deepcopy(prior['jobs'])+[failed,archive_job]
    leaders=eight['leaders']+[receipt['leader']];controls=sorted(set(eight['required_absent_pids'])|set(new_controls))
    check('exact full583 leaders and51 controls',len(leaders)==root['required_next_history_groups']==583 and len(controls)==root['required_next_control_count']==51)
    check('all583 leader identities unique',len({(x['pid'],x['start_ticks'])for x in leaders})==583)
    check('nine completed job receipt references total349',sum(len(job['receipt_refs'])for job in jobs)==349)
    check('baseline234 leaders remain distinct from listed9-job349 receipts',len(leaders)-sum(len(job['receipt_refs'])for job in jobs)==234)
    check('diagnostic42707 absent from completed job prefix',42707 not in [job['session_id']for job in jobs])
    now=datetime.datetime.now(datetime.timezone.utc).isoformat()
    check('source assembly follows final accepted preservation',datetime.datetime.fromisoformat(now)>=datetime.datetime.fromisoformat(final['recorded_utc']))
    history={**prior,'issuer':'source_candidate','recorded_utc':now,'all_jobs_since_disposition_listed':False,
             'all_command_receipts_listed':True,'jobs':jobs,'all_known_control_pids':controls}
    check('closed ten-key history schema conserved',set(history)==keys and history['schema']==prior['schema'])
    check('no forged root issuance or complete runtime history',history['issuer']!='root'and history['all_jobs_since_disposition_listed']is False)
    check('prior seven values remain JSON exact',canonical(history['jobs'][:7])==canonical(prior['jobs']))
    history_ref=save('history.json',history)
    vectors={'schema':'persistent_string_promotion_nine_completed_job_prefix_vectors_v1','history':history_ref,
        'accepted_prior_history':known('prior'),'accepted_eight_job_metadata':known('eight'),'leaders':leaders,'required_absent_pids':controls,
        'counts':{'full_prior_leaders':467,'failed70628_new_leaders':115,'archive20696_new_leaders':1,'full_leaders':583,
                  'prior_listed_job_receipts':233,'nine_listed_job_receipts':349,'earlier_baseline_leaders_outside_listed_jobs':234,
                  'full_prior_controls':42,'failed70628_controls_added':5,'archive20696_controls_added':4,'full_controls':51},
        'archive_recorded_launcher_ancestry':ancestry,'archive_task_controls':new_controls,
        'current_absence_observed':False,'complete_for_future_admission':False,'proof_acceptance':False,'full_port_complete':False}
    vectors_ref=save('vectors.json',vectors)
    status={'schema':'persistent_string_promotion_completed_prefix_partial_admission_status_v1','history':history_ref,'vectors':vectors_ref,
        'mandatory_for_any_interpretation_of_history':True,'source_only':True,'included_completed_job_count':9,
        'included_sessions':[job['session_id']for job in jobs],'preserved_genuine_null_session_index':3,
        'excluded_job':{'session_id':42707,'reported_state_at_task_assignment':'running','subsequent_terminal_reported_to_author':True,
                        'terminal_evidence_included_in_this_prefix':False,
                        'live_state_observed_by_this_assembly':False},
        'scope':'Nine-job completed-prefix source candidate only. Diagnostic42707 was reported running at assignment. Its later terminal has been reported separately and is deliberately unincorporated here; the additive ten-job successor must bind its complete evidence. This nine-job prefix remains incomplete for future admission.',
        'complete_for_future_admission':False,'runtime_history_validator_must_accept':False,
        'runtime_refusal_reasons':['issuer is source_candidate, not root','all_jobs_since_disposition_listed is false'],
        'root_history_issued':False,'current_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    status_ref=save('partial-admission-status.json',status)
    own=Path(__file__).resolve();checked[str(own)]=digest(own.read_bytes());sizes[str(own)]=own.stat().st_size
    context={'schema':'persistent_string_promotion_generation6_completed_prefix_source_context_v1','history':history_ref,
        'mandatory_partial_admission_status':status_ref,'vectors':vectors_ref,'sources':{key:known(key)for key in FILES},
        'checked_source_and_retained_metadata':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),
        'prior_seven_jobs_canonical_sha256':digest(canonical(prior['jobs']).encode()),
        'failed_job_only_change':'preservation null replaced by exact final root03328 descriptor',
        'archive_collection_adapter':substitutions,'archive_receipt_original_declaration':receipt_ref,'archive_receipt_retained_metadata':retained_receipt,
        'ordinary_jobs_or_live_diagnostic_queried':False,'native_payload_maps_dereferenced':False,
        'archive_payload_read_or_decoded':False,'process_scan_or_lock_used':False,'current_absence_observed':False,
        'root_history_issued':False,'complete_for_future_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    context_ref=save('context.json',context)
    report={'schema':'persistent_string_promotion_generation6_completed_prefix_source_checks_v1','checks_passed':len(checks),'checks':checks,
        'history':history_ref,'mandatory_status':status_ref,'vectors':vectors_ref,'context':context_ref,
        'completed_job_count':9,'full_leader_count':583,'full_control_count':51,'listed_receipt_count':349,
        'source_candidate_not_root_history':True,'complete_for_future_admission':False,'native_payload_maps_dereferenced':False,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    report_ref=save('derivation-report.json',report)
    print(json.dumps({**{k:v for k,v in report.items()if k!='checks'},'report':report_ref},sort_keys=True))


if __name__=='__main__':main()
