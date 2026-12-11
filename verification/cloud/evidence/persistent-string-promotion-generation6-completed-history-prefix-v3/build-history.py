"""Append successful direct diagnostic46293; source/metadata only, no proof credit."""
import ast,copy,datetime,hashlib,json,math,re,shlex
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-generation6-completed-history-prefix-v3';P=E/'persistent-string-promotion-generation6-completed-history-prefix-v2'
O=E/'pool-copy0-v6-qed-factor-root-controls-v1'
FILES={
 'ten_history':(P/'history.json','bf5389e0dde209262cc0a4ab9d8c28b40c494d1712d659e79c3f11fdafce089f'),
 'ten_vectors':(P/'vectors.json','3bf0f07628b30e9dcc8fb3122587422173bf5b1cf206e673dd936ab9467b5919'),
 'ten_status':(P/'partial-admission-status.json','36345506abb7c223ec959476bceec09dd5e56262073d85d11702b8956f4140b5'),
 'ten_manifest':(P/'manifest.json','a86e4919ede58a0403b062f3af3f9590e9809f2eef62c21c40a0202492d14c78'),
 'ten_freeze':(P/'freeze.json','b1ec382486b5eee3d88f7c7799e81a8a91b461b638a742f40912db42ac226009'),
 'collection':(O/'diagnostic-tool-terminal-collection.json','aad1c1d684ec2d126cb84cea3639917c3cbf74e52fa31fcfa5ef277152a2ffb9'),
 'receipt':(E/'pool-copy0-v6-qed-factor-diagnostic-actual-v1/20261211T042526-8bf992fbc4804cb88c17560d2691b173/receipt.json','45971252036f7b16b0a9c9a66a34e4124339fce56f3d455bfc6011ae2cfbdd6f'),
 'request':(O/'diagnostic-command-request.json','60bd81007922267a846b978d9114bd53854213b3873e5cbe611760689fca3457'),
 'ancestry':(O/'live-control-observation.json','93e535c7cff89bb3e0b0a72a677b1064716d46ce88fcc7c6e180e859602ade02'),
 'copy_manifest':(O/'retained-diagnostic-input-manifest.json','7311007cacb4280899351a6722a0af971531bcd17e995d421e780b61669406f2'),
 'source_root':(C/'pool-copy0-v6-qed-factor-root-source-and-copy-review-v1.json','8fae2b2eeb97c82e7dc1aa49a315b445cf7f425439b087a557b9a54b0b0344cc'),
 'previous_proposal':(E/'pool-copy0-v6-timing-diagnostic-source-v1/proposal.json','1191f27466947debd1578708c52cb552b17d1f63ce867440b617acaa26ae29ff'),
 'previous_copy_manifest':(E/'pool-copy0-v6-timing-root-controls-v1/retained-diagnostic-input-manifest.json','a23a7713d04668bc676328426f5df48d92eabcf98b8022b722e7adb36c8bc2c0'),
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
    check('exact pure helper set '+label,len(nodes)==len(names)and {n.name for n in nodes}==set(names))
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'<pure-'+label+'>','exec',dont_inherit=True,optimize=0),scope);return scope

def main():
    ten=doc(known('ten_history'));old_vectors=doc(known('ten_vectors'));old_status=doc(known('ten_status'))
    old_manifest=doc(known('ten_manifest'));old_freeze=doc(known('ten_freeze'))
    check('frozen ten prefix and mandatory status joined',old_status['history']==old_vectors['history']==old_manifest['history']==known('ten_history')and old_freeze['manifest']['sha256']==known('ten_manifest')['sha256'])
    check('previous prefix nonroot/incomplete',ten['issuer']=='source_candidate'and ten['all_jobs_since_disposition_listed']is False and old_status['complete_for_future_admission']is False)
    check('complete prior584/55 and ten rows',len(old_vectors['leaders'])==584 and len(old_vectors['required_absent_pids'])==55 and len(ten['jobs'])==10)
    collection=doc(known('collection'));receipt=doc(known('receipt'));request=doc(known('request'));observation=doc(known('ancestry'))
    manifest=doc(known('copy_manifest'));root=doc(known('source_root'));old_proposal=doc(known('previous_proposal'));old_copy=doc(known('previous_copy_manifest'))
    runner_source=read(known('runner_source')).decode()
    check('request binds actual root source/copy clearance',request['root_review']==known('source_root')and root['issuer']=='root'and root['source_review_passed']is True and root['copy_verified']is True and root['diagnostic_launch_authorized']is True)
    check('root/current retained manifest bindings',root['copy_manifest']==request['copy_manifest']and request['copy_manifest']['sha256']==known('copy_manifest')['sha256'])
    check('isolated candidate809b binding',root['candidate_sha256']==manifest['candidate']['sha256']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'and manifest['independent_source_review']==root['peer']and root['both_statements_imports_models_and_second_proof_unchanged']is True and root['no_admissions_or_kernel_bypass']is True)
    peer=doc(root['peer'])
    check('independent source review carries false proof/full scope',peer['proof_acceptance']is False and peer['full_port_complete']is False)
    check('copy did not modify canonical or old diagnostic context',manifest['canonical_source_modified']is False and manifest['old_timing_context_modified']is False and manifest['usable_as_origin']is False)
    expected_inputs={**manifest['input_sha256'],request['copy_manifest']['path']:request['copy_manifest']['sha256']}
    check('complete588 copied input declarations',receipt['inputs']==expected_inputs and len(expected_inputs)==root['runner_inputs']==588 and len(manifest['input_sha256'])==manifest['copied_file_count']==587)
    old_cwd=old_proposal['diagnostic_copy_cwd'];new_cwd=receipt['cwd']
    check('exact current diagnostic cwd',new_cwd=='/workspace/.proof-native/pool-copy0-v6-qed-factor-diagnostic-v1')
    old_relative={str(Path(path).relative_to(old_cwd)):sha for path,sha in old_copy['input_sha256'].items()}
    new_relative={str(Path(path).relative_to(new_cwd)):sha for path,sha in manifest['input_sha256'].items()}
    check('same587 copied input names',old_relative.keys()==new_relative.keys())
    changed=[path for path in old_relative if old_relative[path]!=new_relative[path]]
    check('only candidate source declaration differs from timing copy',changed==['AguaLArenaPoolCopy0.v']and new_relative[changed[0]]==root['candidate_sha256'])
    old_evidence=old_proposal['diagnostic_evidence_root'];new_evidence=str(FILES['receipt'][0].parent.parent)
    def route(token):
        if token==old_cwd or token.startswith(old_cwd+'/'):return new_cwd+token[len(old_cwd):]
        if token==old_evidence or token.startswith(old_evidence+'/'):return new_evidence+token[len(old_evidence):]
        return token
    argv=['env',*[key+'='+value for key,value in sorted(old_proposal['runtime_environment'].items())],*[route(token)for token in old_proposal['runner_argv_after_preservation_and_verified_copy']]]
    check('exact reviewed direct CLI only fresh route changes',request['tool']=='exec_command'and request['arguments']==collection['start']['arguments']and request['arguments']['cmd']==shlex.join(argv)and request['arguments']['workdir']==str(R))
    check('compiler argv unchanged from reviewed timing interface',request['compiler_argv']==receipt['command']==old_proposal['compiler_argv']==argv[argv.index('--')+1:])
    check('runner source exact frozen d6',receipt['runner_sha256']==old_proposal['existing_runner']['sha256']==known('runner_source')['sha256'])
    check('successful isolated command exact terminal',receipt['status']=='command_passed_not_proof_accepted'and type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None and receipt['elapsed_seconds']==2.692760077996354)
    check('same300s4GiB7GiB lock profile',receipt['policy']['timeout_seconds']==root['timeout_seconds']==300 and receipt['policy']['rss_cap_bytes']==root['rss_cap_bytes']==4*2**30 and receipt['policy']['reserve_bytes']==root['reserve_bytes']==7*2**30 and root['shared_lock']=='/workspace/.proof-linux/proof.lock')
    for label,value in [('request',request),('root',root),('manifest',manifest),('receipt',receipt)]:check(label+' proof/full remain false',value['proof_acceptance']is False and value['full_port_complete']is False)
    envelope={'attempt':str(FILES['receipt'][0].parent),'status':receipt['status'],'failure':receipt['failure']}
    source=read(known('terminal_source')).decode();tree=ast.parse(source)
    selected=ast.get_source_segment(source,next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name=='validate_collection'))
    substitutions={'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1':collection['schema'],"canon(outcome) + '\\n'":"json.dumps(outcome,allow_nan=False) + '\\n'"}
    check('fixed candidate diagnostic collection schema',collection['schema']=='pool_copy0_v6_qed_factor_diagnostic_actual_tool_terminal_collection_v1')
    for old,new in substitutions.items():check('exact successful direct adapter '+old,selected.count(old)==1);selected=selected.replace(old,new)
    ns=pure(source,{'require','canon','same','strict_json','integer','utc','no_acceptance'},{'json':json,'math':math,'re':re,'datetime':datetime,'shlex':shlex,'ROOT':str(R)},'direct-terminal-base')
    exec(compile(selected,'<explicit-successful-direct-linux-job-adapter>','exec',dont_inherit=True,optimize=0),ns)
    ns['validate_collection'](collection,argv,envelope)
    chunks=['995fab','02cbfa'];check('exact complete two timed calls',collection['session_id']==46293 and [call['tool_result']['chunk_id']for call in [collection['start'],*collection['collections']]]==chunks)
    runner_main=ast.get_source_segment(runner_source,next(n for n in ast.parse(runner_source).body if isinstance(n,ast.FunctionDef)and n.name=='main'))
    check('frozen runner returns tool0 for passed command only',"return 0 if record['status'] == 'command_passed_not_proof_accepted' else 1"in runner_main)
    parser=pure(read(known('stat_parser_source')),{'require','integer','parse_proc_stat'},{'re':re},'retained-stat-parser')
    ancestry=observation['recorded_worker_ancestry']
    check('exact candidate raw ancestry chain',[(row['pid'],row['ppid'])for row in ancestry]==[(142476,142473),(142473,142472),(142472,142471),(142471,142469),(142469,599),(599,0)])
    for row in ancestry:check('root raw candidate ancestry '+str(row['pid']),parser['parse_proc_stat'](row['raw_stat'],row['pid'])==row)
    check('receipt leader identity matches observed worker',all(receipt['leader'][key]==ancestry[0][key]for key in ('pid','ppid','pgrp','start_ticks'))and receipt['leader']['pid']==receipt['leader']['pgrp']==142476 and receipt['leader']['ppid']==142473)
    check('historical complete chain bound to same attempt',observation['attempt']==envelope['attempt']and observation['unobserved_pids']==[]and observation['complete_chain_observed_at_this_time']is True and observation['current_absence_observed']is False)
    def instant(value):return datetime.datetime.fromisoformat(value)
    check('raw observation occurred during recorded diagnostic',instant(receipt['started_utc'])<=instant(observation['recorded_utc'])<=instant(receipt['finished_utc'])<=instant(collection['recorded_utc']))
    controls=sorted(row['pid']for row in ancestry[1:-1]);check('four candidate task controls only',controls==[142469,142471,142472,142473])
    direct={'role':'direct_linux_job_diagnostic','session_id':46293,'actual_command_count':1,'all_command_receipts_listed':True,
        'collection':known('collection'),'collection_schema':collection['schema'],'receipt_refs':[known('receipt')],'control_pids':controls,
        'exit_code':0,'raw_command_exit_code':0,'runner_status':'command_passed_not_proof_accepted','terminal_protocol':'direct_linux_job_cli_v1'}
    check('same12-field direct type without outer fabrication',set(direct)==set(ten['jobs'][9])and len(direct)==12 and not({'outcome','launch_start','preservation'}&set(direct)))
    leaders=old_vectors['leaders']+[receipt['leader']];all_controls=sorted(set(old_vectors['required_absent_pids'])|set(controls))
    history={**ten,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'jobs':copy.deepcopy(ten['jobs'])+[direct],'all_known_control_pids':all_controls}
    check('firstten jobs unchanged',canonical(history['jobs'][:10])==canonical(ten['jobs']))
    check('eleven jobs351 receipts plus234 baseline585leaders',len(history['jobs'])==11 and sum(len(job['receipt_refs'])for job in history['jobs'])==351 and len(leaders)==585 and len(leaders)-351==234)
    check('full585 distinct leaders and59 controls',len({(row['pid'],row['start_ticks'])for row in leaders})==585 and len(all_controls)==59)
    check('no root or complete-runtime authority',history['issuer']=='source_candidate'and history['all_jobs_since_disposition_listed']is False and history['schema']=='persistent_string_promotion_completed_prefix_with_direct_linux_job_v1')
    for name,mutate in [('omitted terminal poll',lambda value:value['collections'].clear()),('relabeled failed tool terminal',lambda value:value['collections'][-1]['tool_result'].__setitem__('exit_code',1)),('missing poll timestamp',lambda value:value['collections'][0].pop('recorded_utc'))]:
        altered=copy.deepcopy(collection);mutate(altered)
        try:
            if [call['tool_result']['chunk_id']for call in [altered['start'],*altered['collections']]]!=chunks:raise ValueError('missing complete returns')
            ns['validate_collection'](altered,argv,envelope)
        except (ValueError,RuntimeError,KeyError,TypeError):checks.append('negative direct protocol refused: '+name)
        else:raise ValueError('bad direct protocol accepted: '+name)
    history_ref=save('history.json',history)
    protocol={'schema':'persistent_string_promotion_direct_linux_job_diagnostic_metadata_protocol_v1','history':history_ref,'job_index':10,
        'collection':known('collection'),'actual_chunk_ids':chunks,'exact_command_request':known('request'),'root_source_and_copy_review':known('source_root'),
        'previous_reviewed_cli_interface':known('previous_proposal'),'retained_copy_manifest':known('copy_manifest'),'receipt':known('receipt'),
        'stdout_envelope':envelope,'terminal_adapter_substitutions':substitutions,'tool_exit_code':0,'raw_command_exit_code':0,
        'runner_status':'command_passed_not_proof_accepted','elapsed_seconds':2.692760077996354,'outer_envelope_exists':False,
        'isolated_module_success_only':True,'whole_target_kernel_or_endpoint_accepted':False,'v7_runtime_validator_supports_this_row':False,
        'native_input_hashes_are_declarations_not_rehashed_here':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    protocol_ref=save('direct-job-protocol.json',protocol)
    vectors={'schema':'persistent_string_promotion_eleven_completed_job_prefix_vectors_v1','history':history_ref,'previous_vectors':known('ten_vectors'),
        'leaders':leaders,'required_absent_pids':all_controls,'counts':{'full_leaders':585,'full_controls':59,'listed_job_receipts':351,'earlier_baseline_leaders_outside_listed_jobs':234},
        'candidate_diagnostic_recorded_ancestry':ancestry,'candidate_diagnostic_task_controls':controls,'root_ancestry_observation':known('ancestry'),
        'current_absence_observed':False,'complete_for_future_admission':False,'proof_acceptance':False,'full_port_complete':False}
    vectors_ref=save('vectors.json',vectors)
    status={'schema':'persistent_string_promotion_completed_prefix_partial_admission_status_v1','history':history_ref,'vectors':vectors_ref,
        'mandatory_for_any_interpretation_of_history':True,'direct_job_protocol':protocol_ref,'source_only':True,'included_completed_job_count':11,
        'included_sessions':[job['session_id']for job in history['jobs']],'candidate_diagnostic46293_terminal_incorporated':True,
        'all_intervening_or_subsequent_jobs_claimed_complete':False,'complete_for_future_admission':False,'root_review_and_admission_pending':True,
        'scope':'Eleven completed jobs at this bounded source prefix. Isolated candidate diagnostic success grants no whole-target kernel, endpoint or reusable-origin acceptance. No live job lookup, subsequent-job census or fresh absence was performed.',
        'runtime_history_validator_must_accept':False,'runtime_refusal_reasons':['source_candidate issuer','false all_jobs_since_disposition_listed','source-only schema with unsupported direct-job rows'],
        'root_history_issued':False,'current_absence_observed':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    status_ref=save('partial-admission-status.json',status)
    own=Path(__file__).resolve();checked[str(own)]=digest(own.read_bytes());sizes[str(own)]=own.stat().st_size
    context={'schema':'persistent_string_promotion_generation6_eleven_prefix_source_context_v1','history':history_ref,'mandatory_partial_admission_status':status_ref,
        'vectors':vectors_ref,'direct_job_protocol':protocol_ref,'sources':{key:known(key)for key in FILES},
        'checked_source_and_retained_metadata':dict(sorted(checked.items())),'file_sizes':dict(sorted(sizes.items())),
        'ten_jobs_canonical_sha256':digest(canonical(ten['jobs']).encode()),'new_direct_job_has_no_outer_envelope':True,
        'copied_input_and_runtime_binary_maps_dereferenced':False,'canonical_source_modified':False,'process_scan_or_lock_used':False,
        'proof_tools_or_diagnostic_launched':False,'root_history_issued':False,'complete_for_future_admission':False,
        'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    context_ref=save('context.json',context)
    report={'schema':'persistent_string_promotion_generation6_eleven_prefix_source_checks_v1','checks_passed':len(checks),'checks':checks,
        'history':history_ref,'mandatory_status':status_ref,'vectors':vectors_ref,'context':context_ref,'direct_protocol':protocol_ref,
        'completed_job_count':11,'full_leader_count':585,'full_control_count':59,'listed_receipt_count':351,'source_candidate_not_root_history':True,
        'complete_for_future_admission':False,'native_payload_maps_dereferenced':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
    report_ref=save('derivation-report.json',report)
    print(json.dumps({**{key:value for key,value in report.items()if key!='checks'},'report':report_ref},sort_keys=True))

if __name__=='__main__':main()
