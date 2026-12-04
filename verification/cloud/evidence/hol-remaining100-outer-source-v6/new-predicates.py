def failed_execute53314(snapshot, gate, previous):
    """Exact collected failed-prefix scheduling boundary; not a kernel result."""
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection=snapshot.json(gate['collection'],gate['pins'][gate['collection']])
    outcome=snapshot.json(gate['outcome'],gate['pins'][gate['outcome']])
    require(set(collection)=={'schema','session_id','collected_by_root_utc','retained_result','full_port_complete'} and
            collection['schema']=='prefix1713_execute_exact_tool_collection_v2','wrong53314 exact collection')
    integer(collection['session_id'],'53314 collected session',expected=53314)
    returned=collection['retained_result']
    integer(returned['exit_code'],'53314 collected exit',expected=1)
    require(type(returned['chunk_id'])is str and returned['chunk_id'],'missing53314 terminal chunk')
    require(type(returned['wall_time_seconds'])in(int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid53314 terminal duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'53314 collected stdout differs')
    require(outcome['schema']=='prefix1713_actual_execute_outer_outcome_v2' and
            same_json(outcome['command_argv'],gate['expected_argv']) and outcome['outer_log']==gate['original_outer_log'],'wrong53314 outer identity')
    integer(outcome['outer_exit_code'],'53314 outer exit',expected=1)
    require(collection['full_port_complete']is False and outcome['usable_as_origin']is False,'53314 claims acceptance')
    result=snapshot.json(gate['result'],gate['pins'][gate['result']])
    require(result['schema']=='rocq_failed_main_prefix_kernel_result_v3' and result['status']=='not_passed' and
            result['usable_as_origin']is False and type(result['exception'])is str and result['exception'],'53314 wrong failed result')
    require(same_json(result['commands'],gate['expected_commands']) and len(result['commands'])==1 and
            result['commands'][0]['label']=='coqdep_sort','53314 unexpected command/kernel history')
    require(not any(k in result for k in ('kernel_receipt','kernel_result','assumption_categories','recursive_kernel_checked')),'53314 falsely claims kernel')
    for name in ('producer_sha256','common_sha256','request_sha256','preflight_sha256'):
        require(result[name]==gate['result_bindings'][name],'53314 failed result binding differs: '+name)
    reference=result['commands'][0]
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']])
    require(reference['receipt']==gate['original_receipt'] and reference['receipt_sha256']==gate['pins'][gate['receipt']],'53314 receipt descriptor differs')
    integer(receipt['schema'],'53314 runner schema',expected=1);integer(receipt['exit_code'],'53314 coqdep exit',expected=0)
    require(receipt['status']=='command_passed_not_proof_accepted' and receipt['failure']is None and
            receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','53314 not completed coqdep')
    require(same_json(receipt['command'],gate['expected_child_argv']) and receipt['cwd']==gate['expected_cwd'] and
            same_json(receipt['policy'],gate['expected_child_policy']),'53314 child identity differs')
    require(receipt['outputs']=={} and receipt['expected_outputs']==[],'53314 unexpected coqdep outputs')
    validate_leader(receipt['leader'])
    diagnosis=snapshot.json(gate['diagnosis'],gate['pins'][gate['diagnosis']])
    require(diagnosis['schema']=='prefix1713_execute_root_failure_observation_v2','wrong53314 diagnosis')
    integer(diagnosis['session_id'],'53314 diagnosed session',expected=53314);integer(diagnosis['outer_exit_code'],'53314 diagnosed exit',expected=1)
    integer(diagnosis['actual_commands_started'],'53314 command count',expected=1);integer(diagnosis['coqdep_exit_code'],'53314 diagnosed coqdep',expected=0)
    require(same_json(diagnosis['actual_command_labels'],['coqdep_sort']) and diagnosis['kernel_started']is False and
            diagnosis['adjacency_started']is False and diagnosis['usable_as_origin']is False,'53314 diagnosis claims proof/second command')
    require(diagnosis['receipt']==gate['original_receipt'] and diagnosis['receipt_sha256']==reference['receipt_sha256'] and
            diagnosis['result_sha256']==gate['pins'][gate['result']],'53314 diagnosis linkage differs')
    require(diagnosis['checked_files'][gate['original_outer_log']]==gate['pins'][gate['log']],'53314 retained log hash differs')
    absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    require(absence['schema']=='prefix1713_execute_failure_terminal_absence_v2' and absence['usable_as_origin']is False,'wrong53314 absence scope')
    integer(absence['launcher_pid'],'53314 launcher pid',positive=True)
    require(absence['launcher_pid']==gate['launcher_pid'] and absence['launcher_pid_absent']is True,'53314 launcher identity differs')
    leaders=list(previous['leaders'])+[receipt['leader']]
    require(len(leaders)==82,'wrong53314 complete group count');exact_leaders(absence['leaders'],leaders)
    validate_absence(absence,leaders,gate['observation_count'])
    require(same_json(absence['groups'],sorted(r['pgrp']for r in leaders)),'wrong53314 group vector')
    require(all(r['pid']not in previous['required_absent_pids']+[absence['launcher_pid']]for r in absence['observations']),'prior launcher still observed')
    times=[timestamp(previous['latest_absence_finished']),timestamp(outcome['started_utc']),timestamp(receipt['started_utc']),
           timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),timestamp(collection['collected_by_root_utc']),
           timestamp(absence['started_utc']),timestamp(absence['finished_utc'])]
    require(times==sorted(times),'53314 terminal/receipt/absence chronology differs')
    false_flags(outcome,result,receipt,diagnosis,absence)
    return {'collection':collection,'outcome':outcome,'leaders':[receipt['leader']],
            'launcher_pid':absence['launcher_pid'],'absence_finished':absence['finished_utc'],
            'status':'failed_after_coqdep_sort_before_adjacency_or_kernel','proof_acceptance':False,'full_port_complete':False}


def predecessors(snapshot, plan):
    previous=predecessors_before_execute(snapshot,plan)
    last=failed_execute53314(snapshot,plan['predecessors']['execute53314'],previous)
    return {**previous,'execute53314':last,'leaders':previous['leaders']+last['leaders'],
            'required_absent_pids':previous['required_absent_pids']+[last['launcher_pid']],
            'latest_absence_finished':last['absence_finished']}


def canonical_gate_path(snapshot, path):
    require(type(path)is str and Path(path).is_absolute() and str(Path(path))==path and '..'not in Path(path).parts,
            'root gate must have a canonical absolute lexical spelling')
    lexical=Path(path);root=CLOUD/'evidence'
    require(lexical.is_relative_to(root) and lexical!=root,'root gate must be inside repository evidence')
    for parent in reversed(lexical.parents):
        require(stat.S_ISDIR(parent.lstat().st_mode) and not parent.is_symlink() and parent.resolve(strict=True)==parent,
                'root gate ancestor must be a real canonical directory')
    leaf=lexical.lstat()
    require(stat.S_ISREG(leaf.st_mode) and leaf.st_nlink==1 and lexical.resolve(strict=True)==lexical,
            'root gate must be an exclusive regular canonical file')
    _,canonical=snapshot.bind(lexical)
    require(canonical==lexical,'root gate alias refused')
    return lexical


def root_scheduling_gate(snapshot, plan, path, digest, previous):
    require(type(digest)is str and re.fullmatch('[0-9a-f]{64}',digest)is not None,'root scheduling SHA required')
    path=canonical_gate_path(snapshot,path)
    gate=snapshot.json(path,digest)
    fields={'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc','plan','launcher',
            'producer_plan','command_argv','resource_policy','destinations','baseline_execute_absence','intervening_jobs',
            'fresh_root_absence','proof_acceptance','full_port_complete'}
    require(type(gate)is dict and set(gate)==fields,'wrong HOL scheduling gate fields')
    require(gate['schema']=='hol_remaining100_root_one_shot_schedule_v1' and gate['issuer']=='root','root-only HOL scheduling gate required')
    require(gate['one_shot']is True and gate['serial_slot_assigned']is True and gate['all_intervening_jobs_listed']is True,'latest root slot not explicitly assigned')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'gate selects another HOL plan')
    require(type(gate['launcher'])is dict and set(gate['launcher'])=={'path','sha256'} and
            gate['launcher']['path']==str(Path(__file__).absolute()) and
            type(gate['launcher']['sha256'])is str and re.fullmatch('[0-9a-f]{64}',gate['launcher']['sha256'])is not None,'gate selects another launcher')
    snapshot.file(__file__,gate['launcher']['sha256'])
    require(same_json(gate['producer_plan'],{'path':str(CLOUD/'remaining100-linux-plan-v3.json'),'sha256':plan['producer_plan_sha256']}) and
            same_json(gate['command_argv'],plan['argv']) and same_json(gate['resource_policy'],plan['resource_policy']),'gate producer/argv/resource identity differs')
    require(same_json(gate['destinations'],{'build':str(BUILD),'evidence':str(EVIDENCE),'log':str(LOG),'outer_evidence':str(OUT)}),'gate destination identity differs')
    baseline=plan['predecessors']['execute53314']
    require(same_json(gate['baseline_execute_absence'],{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}),'gate baseline53314 absence differs')
    require(type(gate['intervening_jobs'])is list,'missing intervening-job list')
    leaders=list(previous['leaders']);absent_pids=list(previous['required_absent_pids']);last=timestamp(previous['latest_absence_finished']);sessions=set()
    for job in gate['intervening_jobs']:
        fields={'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs','unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed'}
        require(type(job)is dict and set(job)==fields,'wrong later-job fields')
        require(job['all_command_receipts_listed']is True,'every later receipt must be root-enumerated')
        session=integer(job['session_id'],'later session',positive=True);require(session not in sessions,'duplicate later session');sessions.add(session)
        exit_code=integer(job['exit_code'],'later exit');require(exit_code in (0,1),'later terminal exit outside selected contract')
        collection=descriptor(snapshot,job['collection']);outcome=descriptor(snapshot,job['outcome'])
        require(collection['schema']==job['collection_schema'] and outcome['schema']==job['outcome_schema'],'later terminal schema differs')
        integer(collection['session_id'],'later collected session',expected=session);integer(collection['arguments']['session_id'],'later collection argument',expected=session)
        require(collection['tool']=='write_stdin','later job not explicitly collected')
        returned=collection['tool_result'];integer(returned['exit_code'],'later collected exit',expected=exit_code);integer(outcome['outer_exit_code'],'later outcome exit',expected=exit_code)
        require(type(returned['chunk_id'])is str and returned['chunk_id'],'later terminal chunk absent')
        require(type(returned['wall_time_seconds'])in(int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid later duration')
        require(same_json(strict_json_loads(returned['output']),outcome),'later collected output differs');false_flags(collection,outcome)
        require(last<=timestamp(outcome['started_utc'])<=timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'later collection chronology differs')
        last=prefix_timestamp(collection['recorded_utc'])
        require(type(job['receipt_refs'])is list and type(job['unrecorded_child_group_identity'])is bool,'later receipt identity types differ')
        if job['receipt_refs']:
            require(job['unrecorded_child_group_identity']is False,'recorded identity marked unrecorded')
            for ref in job['receipt_refs']:
                receipt=descriptor(snapshot,ref);integer(receipt['schema'],'later runner schema',expected=1);integer(receipt['exit_code'],'later runner exit')
                require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','later receipt not selected runner scope')
                require(receipt['status']in('command_passed_not_proof_accepted','command_failed','resource_stopped') and
                        ((receipt['exit_code']==0)==(receipt['status']=='command_passed_not_proof_accepted')),'later runner not consistently terminal')
                require(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=timestamp(outcome['finished_utc']),'later receipt chronology differs')
                validate_leader(receipt['leader']);leaders.append(receipt['leader']);false_flags(receipt)
        else:
            require(job['unrecorded_child_group_identity']is True,'missing later receipt identity not explicit')
            require(session not in plan['root_gate_contract']['required_recorded_receipt_sessions'],'known guarded job receipt is missing')
        integer(job['launcher_pid'],'later launcher PID',positive=True);absent_pids.append(job['launcher_pid'])
    require(set(plan['root_gate_contract']['required_intervening_sessions'])<=sessions,'known archive12663 or later required job not collected')
    leader_union(leaders)
    absence=descriptor(snapshot,gate['fresh_root_absence'])
    require(absence['schema']=='hol_remaining100_root_one_shot_absence_v1','wrong fresh root absence schema');exact_leaders(absence['leaders'],leaders)
    require(type(absence['observations'])is list and absence['observations'],'empty root absence')
    validate_absence(absence,leaders,len(absence['observations']))
    require(same_json(absence['groups'],sorted(r['pgrp']for r in leaders)),'root absence group union differs')
    require(all(r['pid']not in absent_pids for r in absence['observations']),'prior launcher observed in root absence')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=timestamp(gate['issued_utc']),'root gate issued before collection/absence')
    false_flags(gate,absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],'intervening_sessions':sorted(sessions),
            'leaders':leaders,'required_absent_pids':absent_pids,'proof_acceptance':False,'full_port_complete':False,
            'scope':'Root attests complete later-job enumeration and assigns this one-shot slot; no proof or automatic readiness claim.'}


def preflight(snapshot, gate_path, gate_sha):
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    review=snapshot.json(plan['root_review']['path'],plan['root_review']['sha256'])
    require(review['schema']=='hol_remaining100_v3_root_source_review' and review['source_review_passed']is True and
            review['same_recipe_and_resource_limits_except_fresh_paths']is True and
            review['current_installed_payloads_rehashed']is False,'wrong V3 root source review')
    integer(review['checked_inputs'],'root V3 input count',expected=187);require(len(review['checked_files'])==187,'wrong root V3 checked set')
    false_flags(review)
    for path,digest in review['checked_files'].items():snapshot.file(path,digest)
    prior_review=snapshot.json(plan['resource_basis_root_review']['path'],plan['resource_basis_root_review']['sha256'])
    require(prior_review['resource_proposal_approved']is True and prior_review['actual_execution_authorized']is False and
            prior_review['full_port_complete']is False,'wrong unchanged resource approval basis')
    snapshot.file(__file__)
    producer_plan=snapshot.json(CLOUD/'remaining100-linux-plan-v3.json',plan['producer_plan_sha256'])
    require(same_json(producer_plan['launch_argv'],plan['argv']) and producer_plan['build_dir']==str(BUILD) and
            producer_plan['evidence_dir']==str(EVIDENCE),'changed exact V3 producer launch')
    for path,digest in producer_plan['source_and_helper_pins'].items():snapshot.file(path,digest)
    data=contract.load_contract(snapshot)
    for source in data['sources']:snapshot.file(source['source'],source['source_sha256'])
    contract.check_tool_identities(snapshot,data)
    observations=snapshot.json(CLOUD/'evidence/hol-remaining100-source-v1/interpreter-chain.json',plan['interpreter_observation_sha256'])
    for row in observations['selected_executables']:
        if 'shebang'in row:
            content=snapshot.read(row['supplied_path'],row['sha256'])
            require(content.split(b'\n',1)[0].decode('ascii')==row['shebang'],'selected bytecode interpreter changed')
    python=plan['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    for name,value in env.items():
        if value and (name in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES','PYTHONOPTIMIZE','PYTHONPATH','PYTHONHOME','PYTHONSTARTUP')or name.startswith(('LD_','DYLD_'))):
            raise ValueError('unsupported active launch override: '+name)
    require(shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and
            str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'Python interpreter identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan);gate=root_scheduling_gate(snapshot,plan,gate_path,gate_sha,previous)
    memory=linux_job.memory_sample()
    require(type(memory['effective_headroom_bytes'])is int and memory['effective_headroom_bytes']>=8*1024**3,'actual headroom below8GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)}
    require(all(type(v)is int and v>=4*1024**3 for v in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,EVIDENCE,LOG))
    for parent in (BUILD.parent,EVIDENCE.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    bindings=snapshot.finish()
    # No provenance callbacks follow: fresh current process observation is last.
    groups=scan_groups(gate['leaders'])
    if any(r['pid']in gate['required_absent_pids']for r in groups['observations']):
        groups['errors'].append({'error':'prior launcher PID remains'});raise GroupScanRefusal(groups)
    return plan,env,{'schema':'hol_remaining100_actual_launch_preflight_v6','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':gate,'prior_group_scan':groups,
        'memory':memory,'minimum_headroom_bytes':8*1024**3,'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,
        'command_argv':plan['argv'],'resource_policy':plan['resource_policy'],'source_modules':100,'exact_exports':516,'prospective_math_prefix':342,
        'current_full_toolchain_reauthentication_delegated_to_reviewed_V3_producer':True,
        'proof_acceptance':False,'full_port_complete':False,'scope':'One-shot scheduling only; actual106commands and completed proof audit remain separate.'}


def main():
    optimization_guard()
    parser=argparse.ArgumentParser()
    parser.add_argument('--root-scheduling-gate',required=True)
    parser.add_argument('--root-scheduling-gate-sha256',required=True)
    args=parser.parse_args()
    fresh((BUILD,EVIDENCE,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'hol_remaining100_outer_start_v6','recorded_utc':utc(),'launcher_pid':os.getpid(),
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False})
    started=utc();child_exit=None;plan=None
    try:
        plan,env,record=preflight(Snapshot(),args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,EVIDENCE,LOG))
        with LOG.open('x')as stream:
            child_exit=subprocess.call(plan['argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env)
            stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');status='producer_exited_zero_not_proof_accepted'if child_exit==0 else'producer_failed';outer_exit=child_exit
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'hol_remaining100_outer_failure_v6','recorded_utc':utc(),'exception':traceback.format_exc(),
            'producer_exit_code':child_exit,'prior_group_scan':error.report if isinstance(error,GroupScanRefusal)else None,
            'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'hol_remaining100_actual_outer_outcome_v6','started_utc':started,'finished_utc':utc(),'status':status,
        'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),'command_argv':None if plan is None else plan['argv'],
        'producer_plan_sha256':'ded34f2e5ebca4530f85a2d726be09531d1e3fe101abc5571d471c9652037ca1',
        'root_gate_path':args.root_scheduling_gate,'root_gate_sha256':args.root_scheduling_gate_sha256,
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)
