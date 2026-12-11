"""Source-only ten-job prefix with an explicit direct-linux_job diagnostic row."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v2'
N=E/'persistent-string-promotion-generation6-completed-history-prefix-v1'
O=E/'pool-copy0-v6-timing-root-controls-v1'
FILES={
 'nine_history':(N/'history.json','5059f19454b60494578f1c62d94fb7f1605a4a68aa4ea71a69cd9ec3cf54b0d9'),
 'nine_vectors':(N/'vectors.json','44ac6bc98bd6de1b4d5ca6686f00a197684bc3a3649d09526ac1ebe8072a3704'),
 'nine_status':(N/'partial-admission-status.json','34ceaa5cbe1679b09e3dac6294dbba76cfa73934a62f30bd4b8feb04f81b8193'),
 'nine_manifest':(N/'manifest.json','a9532108a40030a4aee63294c23d670972a4413b290ca55dff56599fcf610441'),
 'nine_freeze':(N/'freeze.json','d4024e1eef095170b5b46aec6a8f855856d7e8a984ddc5a46222f4cbd089b071'),
 'collection':(O/'diagnostic-tool-terminal-collection.json','9eee0a03bb256814c6fa26f00fe8b8d3e457ceb1adeb045cd40b1a0990464d08'),
 'receipt':(E/'pool-copy0-v6-timing-diagnostic-actual-v1/20261211T041115-cdeeb65229554cd7b25dcffd209623e2/receipt.json','7394d85f24acdefbed3025fa5fa153dfdbc6de8eed4b10989d7a7157b3a79834'),
 'request':(O/'diagnostic-command-request.json','f19b6307c62b910b293b2c0aa6fc989fa99511a3ed00c056a1e07f063353d12b'),
 'ancestry':(O/'diagnostic-live-control-observation.json','2566fcacd2f4a6567df1535e24a6a73b5e26815ca8bfb151bd4481bcf46d461b'),
 'copy_root':(O/'copy-actual-root-acceptance.json','f31bfeb6daf5692bd6df88cde4d93a337822bdcb4943c66daf303026ec9d7b29'),
 'copy_manifest':(O/'retained-diagnostic-input-manifest.json','a23a7713d04668bc676328426f5df48d92eabcf98b8022b722e7adb36c8bc2c0'),
 'copy_parameters':(O/'copy-parameters.json','cae869d534f80c878b1c64e8dd9e8662670de8b9adce78e373b1edb7d431bb99'),
 'proposal':(E/'pool-copy0-v6-timing-diagnostic-source-v1/proposal.json','1191f27466947debd1578708c52cb552b17d1f63ce867440b617acaa26ae29ff'),
 'source_root':(C/'pool-copy0-v6-timing-diagnostic-root-source-review-v1.json','2883a2d2d03d92f9f5ebd2ef3f85e51d55c9668ab99554651f83cc4c79c277a0'),
 'runner_source':(C/'linux_job.py','d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'),
 'terminal_source':(E/'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py','35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3'),
 'stat_parser_source':(E/'launch-persistent-string-promotion-actual-v9.py','c56b5ef1ceab031936659f1c95c5d086150a3127f5d7303032e373a3fcfa9a6f'),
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
    path=Path(ref['path']);check('repository source/metadata path '+path.name,path.is_relative_to(C)and path.resolve(strict=True)==path and not path.is_symlink())
    raw=path.read_bytes();check('finite authenticated input '+path.name,len(raw)<=16*1024**2 and digest(raw)==ref['sha256'])
    checked[str(path)]=ref['sha256'];sizes[str(path)]=len(raw);return raw
def doc(ref):return json.loads(read(ref))
def save(name,value):
    raw=encode(value)
    with(H/name).open('xb')as stream:stream.write(raw)
    return descriptor(H/name,digest(raw))
def pure(source,names,scope,label):
    nodes=[n for n in ast.parse(source).body if isinstance(n,ast.FunctionDef)and n.name in names]
    check('exact pure function set '+label,len(nodes)==len(names)and {n.name for n in nodes}==set(names))
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-'+label+'>','exec',dont_inherit=True,optimize=0),scope);return scope

def main():
    nine=doc(known('nine_history'));old_vectors=doc(known('nine_vectors'));old_status=doc(known('nine_status'))
    prior_manifest=doc(known('nine_manifest'));prior_freeze=doc(known('nine_freeze'))
    check('nine immutable candidate and mandatory sidecar bound',old_status['history']==old_vectors['history']==prior_manifest['history']==known('nine_history')and prior_freeze['manifest']['sha256']==known('nine_manifest')['sha256'])
    check('nine prefix remains intentionally nonroot incomplete',nine['issuer']=='source_candidate'and nine['all_jobs_since_disposition_listed']is False and old_status['complete_for_future_admission']is False)
    check('nine full vectors583/51',len(old_vectors['leaders'])==583 and len(old_vectors['required_absent_pids'])==51 and len(nine['jobs'])==9)
    collection=doc(known('collection'));receipt=doc(known('receipt'));request=doc(known('request'));observation=doc(known('ancestry'))
    copy_root=doc(known('copy_root'));copy_manifest=doc(known('copy_manifest'));copy_parameters=doc(known('copy_parameters'));proposal=doc(known('proposal'));source_root=doc(known('source_root'))
    runner_source=read(known('runner_source')).decode()
    check('frozen linux_job source matches proposal/root/receipt',proposal['existing_runner']==known('runner_source')and receipt['runner_sha256']==known('runner_source')['sha256']and copy_root['checked_files'][known('runner_source')['path']]==known('runner_source')['sha256'])
    check('root reviewed source and exact diagnostic compiler argv',source_root['issuer']=='root'and source_root['source_review_passed']is True and source_root['compiler_argv']==proposal['compiler_argv']==request['compiler_argv']==receipt['command'])
    check('root source conditional copy and diagnostic authority',source_root['copy_preparation_authorized_after_concrete_preservation_acceptance']is True and source_root['diagnostic_launch_authorized_after_verified_copy_handoff']is True)
    read(source_root['copy_helper'])
    check('root copy acceptance links reviewed source and proposal',copy_root['issuer']=='root'and copy_root['diagnostic_launch_authorized']is True and copy_root['copy_terminal_exit_code']==0 and copy_root['copied_input_hashes_and_recorded_identities_rechecked']is True and copy_root['checked_files'][known('source_root')['path']]==known('source_root')['sha256']and copy_root['checked_files'][known('proposal')['path']]==known('proposal')['sha256'])
    check('exact retained manifest shadows native declaration only',copy_root['copy_manifest']==request['copy_manifest']and request['copy_manifest']['sha256']==known('copy_manifest')['sha256']and copy_manifest['parameters']==known('copy_parameters')and copy_manifest['reviewed_proposal']==known('proposal'))
    check('copy manifest joins accepted preservation parameters',copy_manifest['accepted_preservation']=={key:value for key,value in copy_parameters.items()if key in copy_manifest['accepted_preservation']})
    expected_inputs={**copy_manifest['input_sha256'],request['copy_manifest']['path']:request['copy_manifest']['sha256']}
    check('complete588 diagnostic declarations joined without payload reads',receipt['inputs']==expected_inputs and len(expected_inputs)==copy_root['runner_inputs']==588 and len(copy_manifest['input_sha256'])==587)
    for label,value in [('request',request),('source_root',source_root),('copy_root',copy_root),('copy_manifest',copy_manifest),('receipt',receipt)]:check(label+' false proof/full flags',value['proof_acceptance']is False and value['full_port_complete']is False)
    argv=['env',*[key+'='+value for key,value in sorted(proposal['runtime_environment'].items())],*proposal['runner_argv_after_preservation_and_verified_copy']]
    check('exact reviewed direct command and request arguments',request['tool']=='exec_command'and collection['start']['tool']=='exec_command'and collection['start']['arguments']==request['arguments']and request['arguments']['cmd']==shlex.join(argv)and request['arguments']['workdir']==str(R))
    check('compiler command last tokens with no shell interpretation',argv[argv.index('--')+1:]==receipt['command']and shlex.split(request['arguments']['cmd'])==argv)
    check('actual diagnostic result is supervised walltime stop',receipt['status']=='resource_stopped'and type(receipt['exit_code'])is int and receipt['exit_code']==-15 and receipt['failure']=='RuntimeError: wall time cap'and receipt['elapsed_seconds']==300.1148986480039)
    check('exact fixed diagnostic resources',receipt['policy']['timeout_seconds']==source_root['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==source_root['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==source_root['reserve_bytes']==7*2**30 and source_root['shared_lock']=='/workspace/.proof-linux/proof.lock')
    envelope={'attempt':str(FILES['receipt'][0].parent),'status':receipt['status'],'failure':receipt['failure']}
    terminal_source=read(known('terminal_source')).decode();tree=ast.parse(terminal_source)
    selected=ast.get_source_segment(terminal_source,next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_collection'))
    substitutions={'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1':'pool_copy0_v6_timing_diagnostic_actual_tool_terminal_collection_v1',"result['exit_code'] == 0":"result['exit_code'] == 1","canon(outcome) + '\\n'":"json.dumps(outcome,allow_nan=False) + '\\n'"}
    for old,new in substitutions.items():check('closed direct terminal adapter '+old,selected.count(old)==1);selected=selected.replace(old,new)
    ns=pure(terminal_source,{'require','canon','same','strict_json','integer','utc','no_acceptance'},{'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex,'ROOT':str(R)},'direct-terminal-base')
    exec(compile(selected,'<explicit-direct-linux-job-terminal-adapter>','exec',dont_inherit=True,optimize=0),ns)
    ns['validate_collection'](collection,argv,envelope)
    chunks=['04dfc4','b6dcc6','b778ad','1749b8','f00f71']
    check('exact full5call diagnostic42707 terminal',collection['session_id']==42707 and [x['tool_result']['chunk_id']for x in [collection['start'],*collection['collections']]]==chunks)
    check('direct stdout has only linux_job three fields',set(envelope)=={'attempt','status','failure'})
    runner_main=ast.get_source_segment(runner_source,next(n for n in ast.parse(runner_source).body if isinstance(n,ast.FunctionDef)and n.name=='main'))
    check('pinned runner CLI maps failed status to exit1',"return 0 if record['status'] == 'command_passed_not_proof_accepted' else 1"in runner_main)
    parser=pure(read(known('stat_parser_source')),{'require','integer','parse_proc_stat'},{'re':re},'retained-stat-parser')
    ancestry=observation['recorded_worker_ancestry']
    check('root observed exact direct ancestry chain',[(row['pid'],row['ppid'])for row in ancestry]==[(140062,140059),(140059,140058),(140058,140057),(140057,140055),(140055,599),(599,0)])
    for row in ancestry:check('retained raw diagnostic ancestry '+str(row['pid']),parser['parse_proc_stat'](row['raw_stat'],row['pid'])==row)
    check('receipt leader links actual root observation',all(receipt['leader'][key]==ancestry[0][key]for key in ('pid','ppid','pgrp','start_ticks'))and receipt['leader']['pid']==receipt['leader']['pgrp']==140062 and receipt['leader']['ppid']==140059)
    check('observation belongs to diagnostic raw request',observation['actual_tool_session']==42707 and observation['request_sha256']==receipt['evidence_files']['request.json']and observation['current_absence_observed']is False)
    def instant(value):return datetime.datetime.fromisoformat(value)
    check('historical observation occurred within recorded diagnostic',instant(receipt['started_utc'])<=instant(observation['recorded_utc'])<=instant(receipt['finished_utc'])<=instant(collection['recorded_utc']))
    controls=sorted(row['pid']for row in ancestry[1:-1])
    check('exact four direct controls exclude worker and persistent service',controls==[140055,140057,140058,140059])
    direct={'role':'direct_linux_job_diagnostic','session_id':42707,'actual_command_count':1,'all_command_receipts_listed':True,
        'collection':known('collection'),'collection_schema':collection['schema'],'receipt_refs':[known('receipt')],
        'control_pids':controls,'exit_code':1,'raw_command_exit_code':-15,'runner_status':'resource_stopped','terminal_protocol':'direct_linux_job_cli_v1'}
    check('closed12field direct row without invented outer',len(direct)==12 and not({'outcome','outcome_schema','launch_start','preservation'}&set(direct)))
    leaders=old_vectors['leaders']+[receipt['leader']];all_controls=sorted(set(old_vectors['required_absent_pids'])|set(controls))
    history={**nine,'schema':'persistent_string_promotion_completed_prefix_with_direct_linux_job_v1',
        'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'jobs':copy.deepcopy(nine['jobs'])+[direct],
        'all_known_control_pids':all_controls}
    check('first9 objects unchanged',canonical(history['jobs'][:9])==canonical(nine['jobs']))
    check('exact ten jobs350 listed receipts plus234 baseline',len(history['jobs'])==10 and sum(len(job['receipt_refs'])for job in history['jobs'])==350 and len(leaders)==584 and len(leaders)-350==234)
    check('full584 distinct leaders and55 controls',len({(row['pid'],row['start_ticks'])for row in leaders})==584 and len(all_controls)==55)
    check('new variant stays false for runtime admission',history['issuer']=='source_candidate'and history['all_jobs_since_disposition_listed']is False and history['schema']!='persistent_string_promotion_post_disposition_history_v7')
    for name,mutator in [('omitted timed poll',lambda d:d['collections'].pop(0)),('wrong final tool exit',lambda d:d['collections'][-1]['tool_result'].__setitem__('exit_code',0)),('untimed poll',lambda d:d['collections'][0].pop('recorded_utc')),('relabelled ordinary collection',lambda d:d.__setitem__('schema','persistent_string_promotion_recovery_actual_tool_terminal_collection_v1'))]:
        changed=copy.deepcopy(collection);mutator(changed)
        try:
            check('fixed chunks', [x['tool_result']['chunk_id']for x in [changed['start'],*changed['collections']]]==chunks)
            ns['validate_collection'](changed,argv,envelope)
        except (ValueError,RuntimeError,KeyError,TypeError):checks.append('negative direct protocol refused: '+name)
        else:raise ValueError('bad direct terminal accepted: '+name)
    history_ref=save('history.json',history)
    protocol={'schema':'persistent_string_promotion_direct_linux_job_diagnostic_metadata_protocol_v1','history':history_ref,'job_index':9,
        'collection':known('collection'),'actual_chunk_ids':chunks,'exact_command_request':known('request'),'reviewed_proposal':known('proposal'),
        'root_source_review':known('source_root'),'copy_root_acceptance':known('copy_root'),'retained_copy_manifest':known('copy_manifest'),
        'receipt':known('receipt'),'stdout_envelope':envelope,'terminal_adapter_substitutions':substitutions,
        'tool_exit_code':1,'raw_command_exit_code':-15,'runner_status':'resource_stopped','outer_envelope_exists':False,
        'v7_ordinary_runtime_validator_supports_this_row':False,'native_input_hashes_are_declarations_not_rehashed_here':True,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    protocol_ref=save('direct-job-protocol.json',protocol)
    vectors={'schema':'persistent_string_promotion_ten_completed_job_prefix_vectors_v1','history':history_ref,'previous_vectors':known('nine_vectors'),
        'leaders':leaders,'required_absent_pids':all_controls,'counts':{'full_leaders':584,'full_controls':55,'listed_job_receipts':350,'earlier_baseline_leaders_outside_listed_jobs':234},
        'diagnostic_recorded_ancestry':ancestry,'diagnostic_task_controls':controls,'root_ancestry_observation':known('ancestry'),
        'current_absence_observed':False,'complete_for_future_admission':False,'proof_acceptance':False,'full_port_complete':False}
    vectors_ref=save('vectors.json',vectors)
    status={'schema':'persistent_string_promotion_completed_prefix_partial_admission_status_v1','history':history_ref,'vectors':vectors_ref,
        'mandatory_for_any_interpretation_of_history':True,'direct_job_protocol':protocol_ref,'source_only':True,'included_completed_job_count':10,
        'included_sessions':[job['session_id']for job in history['jobs']],'diagnostic42707_terminal_incorporated':True,
        'all_intervening_or_subsequent_jobs_claimed_complete':False,'complete_for_future_admission':False,
        'scope':'Ten completed jobs at this explicitly bounded source prefix. No live job lookup or subsequent-job census was performed. Root issuance, supported runtime history validation and fresh complete history/absence remain required; later jobs require an additive successor.',
        'runtime_history_validator_must_accept':False,'runtime_refusal_reasons':['source_candidate issuer','false all_jobs_since_disposition_listed','distinct source-only schema and unsupported direct job variant'],
        'root_history_issued':False,'current_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    status_ref=save('partial-admission-status.json',status)
    own=Path(__file__).resolve();checked[str(own)]=digest(own.read_bytes());sizes[str(own)]=own.stat().st_size
    context={'schema':'persistent_string_promotion_generation6_ten_prefix_source_context_v1','history':history_ref,'mandatory_partial_admission_status':status_ref,
        'vectors':vectors_ref,'direct_job_protocol':protocol_ref,'sources':{key:known(key)for key in FILES},
        'checked_source_and_retained_metadata':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),
        'nine_jobs_canonical_sha256':digest(canonical(nine['jobs']).encode()),'direct_job_is_not_an_ordinary_guard_outer':True,
        'copied_input_and_runtime_binary_maps_dereferenced':False,'process_scan_or_lock_used':False,'proof_tools_or_diagnostic_launched':False,
        'root_history_issued':False,'complete_for_future_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    context_ref=save('context.json',context)
    report={'schema':'persistent_string_promotion_generation6_ten_prefix_source_checks_v1','checks_passed':len(checks),'checks':checks,
        'history':history_ref,'mandatory_status':status_ref,'vectors':vectors_ref,'context':context_ref,'direct_protocol':protocol_ref,
        'completed_job_count':10,'full_leader_count':584,'full_control_count':55,'listed_receipt_count':350,
        'source_candidate_not_root_history':True,'complete_for_future_admission':False,'native_payload_maps_dereferenced':False,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    report_ref=save('derivation-report.json',report)
    print(json.dumps({**{key:value for key,value in report.items()if key!='checks'},'report':report_ref},sort_keys=True))

if __name__=='__main__':main()
