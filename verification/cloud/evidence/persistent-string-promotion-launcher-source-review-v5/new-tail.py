def false_flags(*records):
    for record in records:
        require(record['proof_acceptance'] is False and record['full_port_complete'] is False,'scheduling record claims acceptance')


def leader_union(*groups):
    rows={}
    for group in groups:
        require(type(group) is list,'leader vector is not a list')
        for leader in group:
            validate_leader(leader)
            pid=leader['pid']
            require(pid not in rows,'duplicate leader across scheduling groups')
            rows[pid]=leader
    return rows


def exact_leaders(observed, expected):
    left=leader_union(observed);right=leader_union(expected)
    require(same_json(left,right),'recorded leader union differs')


def collected_pair(snapshot, collection_path, collection_sha, outcome_path, outcome_sha, session, exit_code, collection_schema, outcome_schema):
    collection=snapshot.json(collection_path,collection_sha);outcome=snapshot.json(outcome_path,outcome_sha)
    require(collection['schema']==collection_schema and outcome['schema']==outcome_schema,'terminal schema differs')
    integer(collection['session_id'],'terminal session',expected=session)
    require(collection['tool']=='write_stdin','terminal was not explicitly collected')
    integer(collection['arguments']['session_id'],'collected argument session',expected=session)
    returned=collection['tool_result'];integer(returned['exit_code'],'collected exit',expected=exit_code)
    require(type(returned['chunk_id']) is str and returned['chunk_id'],'missing terminal chunk')
    require(type(returned['wall_time_seconds']) in (int,float) and 0<=returned['wall_time_seconds']<float('inf'),'invalid collection duration')
    require(same_json(strict_json_loads(returned['output']),outcome),'collected terminal output differs')
    integer(outcome['outer_exit_code'],'outer terminal exit',expected=exit_code)
    require(timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'collection predates terminal')
    false_flags(collection,outcome)
    return collection,outcome


def preserved_v2(snapshot, gate):
    descriptor=gate['preservation_collection'];record=snapshot.json(descriptor['path'],descriptor['sha256'])
    require(record['schema']=='persistent_string_promotion_generation2_failure_preservation_collection_v1','wrong generation2 preservation collection')
    integer(record['start']['tool_result']['session_id'],'preservation start session',expected=63652)
    integer(record['terminal']['arguments']['session_id'],'preservation collection session',expected=63652)
    require(record['terminal']['tool']=='write_stdin','preservation not explicitly collected')
    result=record['terminal']['tool_result'];integer(result['exit_code'],'preservation exit',expected=0)
    require(type(result['chunk_id']) is str and result['chunk_id'],'preservation terminal chunk absent')
    output=strict_json_loads(result['output'])
    require(set(output)=={'manifest','manifest_sha256','archive','members'},'wrong preservation terminal fields')
    require(output['manifest']==gate['failure_diagnosis_path'] and output['manifest_sha256']==gate['failure_control_sha256'][gate['failure_diagnosis_path']],'preservation manifest differs')
    diagnosis=snapshot.json(output['manifest'],output['manifest_sha256'])
    require(same_json(output['archive'],diagnosis['archive']) and same_json(output['members'],diagnosis['members']),'preservation archive descriptor differs')
    integer(output['members'],'preserved members',expected=12325)
    require(diagnosis['whole_generation_preserved'] is True and diagnosis['originals_unchanged'] is True and diagnosis['usable_as_origin'] is False,'wrong preservation disposition')
    # Archive paths and old repository source labels remain descriptors only.
    false_flags(record,diagnosis)
    return record


def hol_precommand(snapshot, gate, prior_leaders):
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],18897,1,'hol_remaining100_actual_outer_session_collection_v5','hol_remaining100_actual_outer_outcome_v5')
    require(outcome['status']=='producer_failed' and outcome['producer_exit_code']==1 and type(outcome['producer_exit_code']) is int,'wrong HOL refusal')
    require(same_json(outcome['command_argv'],gate['expected_argv']) and outcome['producer_plan_sha256']==gate['producer_plan_sha256'],'wrong HOL producer identity')
    diagnosis=snapshot.json(gate['diagnosis'],gate['pins'][gate['diagnosis']]);start=snapshot.json(gate['start'],gate['pins'][gate['start']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    require(diagnosis['schema']=='hol_remaining100_root_precommand_failure_observation_v1','wrong HOL diagnosis')
    integer(diagnosis['session_id'],'HOL diagnosed session',expected=18897);integer(diagnosis['outer_exit_code'],'HOL diagnosed exit',expected=1)
    integer(diagnosis['actual_recipe_commands_started'],'HOL recipe commands',expected=0);integer(diagnosis['expected_recipe_commands'],'HOL planned commands',expected=106)
    require(diagnosis['proof_receipt_created'] is False and diagnosis['failure']=='unrecorded selected-toolchain artifact' and diagnosis['failure_phase']=='prepare/predecessor before build mkdir and before guarded command loop','HOL refusal scope differs')
    require(diagnosis['checked_files'][outcome['outer_log']]==gate['log_sha256']==gate['pins'][gate['log']],'HOL retained log identity differs')
    require(absence['schema']=='hol_remaining100_precommand_failure_terminal_absence_v1','wrong HOL absence schema')
    integer(absence['launcher_pid'],'HOL launcher PID',positive=True)
    require(type(start['launcher_pid']) is int and absence['launcher_pid']==start['launcher_pid'] and absence['launcher_pid_absent'] is True,'HOL launcher identity differs')
    require(absence['hol_child_group_identity'] is None and absence['hol_child_group_identity_not_recorded'] is True,'invented HOL child group')
    exact_leaders(absence['leaders'],prior_leaders);require(len(prior_leaders)==79,'wrong pre-HOL group count')
    validate_absence(absence,prior_leaders,gate['observation_count'])
    require(same_json(absence['groups'],sorted(row['pgrp'] for row in prior_leaders)),'HOL recorded groups differ')
    require(all(row['pid']!=absence['launcher_pid'] for row in absence['observations']),'HOL launcher observed after terminal')
    require(prefix_timestamp(collection['recorded_utc'])<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc']),'HOL absence chronology differs')
    false_flags(diagnosis,start,absence)
    return {'collection':collection,'outcome':outcome,'absence_finished':absence['finished_utc'],'launcher_pid':absence['launcher_pid'],'leaders':[],'proof_acceptance':False}


def completed_prefix_metadata(snapshot, gate, prior_leaders):
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],gate['session_id'],0,gate['collection_schema'],gate['outcome_schema'])
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']]);initial=snapshot.json(gate['request'],gate['pins'][gate['request']]);terminal=snapshot.json(gate['terminal'],gate['pins'][gate['terminal']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    for record in (receipt,initial):integer(record['schema'],'completed runner schema',expected=1)
    integer(receipt['exit_code'],'completed runner exit',expected=0)
    require(receipt['status']=='command_passed_not_proof_accepted' and receipt['failure'] is None,'prefix command did not complete normally')
    require('stop_action' not in receipt and 'emergency_stop' not in receipt,'prefix resource stop')
    require(initial['status']=='not_started' and initial['failure'] is None and initial['exit_code'] is None,'wrong prefix initial request')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(receipt[key],initial[key]),'completed prefix request/receipt differs: '+key)
    require(receipt['runner_sha256']==RUNNER_SHA and receipt['cwd']==str(ROOT) and same_json(receipt['command'],gate['expected_argv']),'completed prefix runner identity differs')
    require(same_json(receipt['policy'],gate['expected_policy']) and same_json(receipt['inputs'],gate['expected_inputs']),'completed prefix input/resource descriptors differ')
    require(same_json(receipt['outputs'],gate['expected_outputs']) and same_json(receipt['expected_outputs'],gate['expected_output_paths']),'completed prefix output descriptors differ')
    require(same_json(receipt['evidence_files'],gate['raw_evidence_sha256']),'completed prefix raw receipt set differs')
    require(terminal['schema']==gate['terminal_schema'] and absence['schema']==gate['absence_schema'],'wrong completed prefix metadata schema')
    integer(terminal['session_id'],'completed prefix terminal session',expected=gate['session_id']);integer(terminal['outer_exit_code'],'completed prefix terminal exit',expected=0)
    require(terminal['usable_as_origin'] is False and same_json(terminal['receipt'],gate['receipt_identity']),'prefix preparation/audit is not an origin')
    require(same_json(absence['receipt'],gate['receipt_identity']) and gate['receipt_identity']['sha256']==gate['pins'][gate['receipt']],'completed prefix receipt identity differs')
    require(same_json(absence['leader'],receipt['leader']),'completed prefix leader differs')
    leaders=prior_leaders+[receipt['leader']];require(len(leaders)==gate['group_count'],'completed prefix group count differs');exact_leaders(absence['leaders'],leaders)
    validate_absence(absence,leaders,gate['observation_count']);require(same_json(absence['groups'],sorted(row['pgrp'] for row in leaders)),'completed prefix group vector differs')
    times=[timestamp(receipt['started_utc']),timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),prefix_timestamp(collection['recorded_utc']),timestamp(absence['started_utc']),timestamp(absence['finished_utc'])]
    require(times==sorted(times) and timestamp(outcome['started_utc'])<=times[0],'completed prefix chronology differs')
    if gate['kind']=='preparation':
        require(outcome['actual_proof_execution'] is False and collection['actual_proof_execution'] is False and terminal['actual_kernel_execution'] is False,'preparation claims proof execution')
        require(same_json(outcome['command_argv'],gate['expected_outer_argv']) and outcome['outer_log']==gate['outer_log_descriptor'],'preparation outer identity differs')
        require(same_json(terminal['outputs'],receipt['outputs']),'preparation terminal outputs differ')
    else:
        require(gate['kind']=='readonly_audit' and outcome['usable_as_origin'] is False,'unknown completed-prefix boundary')
        integer(terminal['actual_dependency_compiler_or_kernel_commands'],'readonly audit proof commands',expected=0)
        require(outcome['runner_status']==receipt['status'] and outcome['receipt_sha256']==gate['receipt_identity']['sha256'] and str(Path(outcome['attempt'])/'receipt.json')==gate['receipt_identity']['path'],'audit outcome receipt differs')
        require(terminal['report']['sha256']==receipt['outputs'][terminal['report']['path']],'audit report descriptor differs')
    false_flags(receipt,initial,terminal,absence)
    return {'collection':collection,'outcome':outcome,'leader':receipt['leader'],'leaders':[receipt['leader']],'absence_finished':absence['finished_utc'],'proof_acceptance':False,'usable_as_origin':False}


def predecessors(snapshot, plan):
    previous=legacy_predecessors(snapshot,plan)
    legacy_leaders=[leader for row in previous.values() for leader in row['leaders']]
    gate=plan['predecessors']['promotion694v2'];collection,outcome,receipt,leaders=failed_promotion_v2(snapshot,gate);preservation=preserved_v2(snapshot,gate)
    require(timestamp(previous['prefix1713']['outcome']['finished_utc'])<=timestamp(outcome['started_utc']),'V2 started before legacy preparation terminal')
    require(prefix_timestamp(collection['recorded_utc'])<=prefix_timestamp(preservation['recorded_utc']),'V2 preservation predates collection')
    all_leaders=legacy_leaders+leaders;leader_union(all_leaders);require(len(all_leaders)==79,'legacy plus V2 group count differs')
    hol=hol_precommand(snapshot,plan['predecessors']['hol18897'],all_leaders)
    require(prefix_timestamp(preservation['recorded_utc'])<=timestamp(hol['outcome']['started_utc']),'HOL started before failed-generation preservation')
    prep=completed_prefix_metadata(snapshot,plan['predecessors']['prefix28530'],all_leaders)
    require(timestamp(hol['outcome']['finished_utc'])<=timestamp(prep['outcome']['started_utc']),'preparation started before HOL terminal')
    all_leaders+=prep['leaders'];audit=completed_prefix_metadata(snapshot,plan['predecessors']['audit38403'],all_leaders)
    require(timestamp(prep['outcome']['finished_utc'])<=timestamp(audit['outcome']['started_utc']),'audit started before preparation terminal')
    all_leaders+=audit['leaders'];require(len(all_leaders)==81,'baseline must include81groups')
    return {'legacy':previous,'failed694v2':{'collection':collection,'outcome':outcome,'leaders':leaders,'preservation':preservation,'proof_acceptance':False},'hol18897':hol,'prefix28530':prep,'audit38403':audit,'leaders':all_leaders,'required_absent_pids':[hol['launcher_pid']],'latest_absence_finished':audit['absence_finished'],'proof_acceptance':False,'full_port_complete':False}


def verify_recipe(snapshot, plan):
    recipe=snapshot.json(plan['recipe']['path'],plan['recipe']['sha256']);peer=snapshot.json(plan['independent_recipe_review']['path'],plan['independent_recipe_review']['sha256']);review=snapshot.json(plan['root_recipe_review']['path'],plan['root_recipe_review']['sha256'])
    require(recipe['schema']=='persistent_string_promotion_partial583_launch_candidate_v3','wrong V3 recipe')
    require(review['schema']=='persistent_string_promotion_launch_root_source_review_v3' and review['source_review_passed'] is True and review['actual_compiler_or_kernel_check'] is False,'wrong root V3 source review')
    require(peer['source_review_pass'] is True and peer['candidate_sha256']==plan['recipe']['sha256'],'wrong independent V3 source review')
    for record in (recipe,peer,review):require(record['execution_authorization'] is False,'source review claims authorization')
    for record in (recipe,peer):require(record['actual_job_started'] is False,'source packet claims actual execution')
    false_flags(recipe,peer,review)
    integer(review['checked_inputs'],'root current input count',expected=864);require(len(review['checked_files'])==864,'wrong root current map')
    for path,digest in review['checked_files'].items():
        p=Path(path);snapshot.file(p if p.is_absolute() else ROOT/p,digest)
    request=recipe['outer_request_expected'];require(same_json(recipe['command_argv'],plan['command_argv']) and recipe['cwd']==str(ROOT),'V3 producer argv differs')
    require(request['build']==str(BUILD) and recipe['driver_sha256']==plan['driver_sha256'],'V3 build/driver differs')
    encoded=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();digest=hashlib.sha256(encoded).hexdigest()
    require(digest==recipe['outer_request_expected_sha256']==review['expected_request_sha256']==peer['expected_request_sha256']==plan['expected_request_sha256'],'V3 exact request differs')
    require(same_json(request['resource_contract'],plan['resource_contract']) and same_json(recipe['resource_contract'],plan['resource_contract']),'V3 resources differ')
    require(request['partial_result_sha256']==recipe['partial_certificate_sha256']==plan['partial_certificate_sha256'],'original583 origin differs')
    snapshot.file(request['partial_result'],plan['partial_certificate_sha256']);snapshot.file(recipe['command_argv'][1],plan['driver_sha256']);snapshot.file(request['plan'],recipe['plan_sha256']);snapshot.file(request['source_pins'],recipe['source_pins_sha256'])
    integer(recipe['source_modules'],'recipe module count',expected=694)
    for record in (review,peer):integer(record['module_count'],'review module count',expected=694)
    require(recipe['expected_reuse']==review['expected_reuse']==peer['expected_reuse']==577 and recipe['expected_compile']==review['expected_fresh']==peer['expected_fresh_compiles']==117,'V3 reuse/fresh partition differs')
    return recipe


def descriptor(snapshot, value):
    require(type(value) is dict and set(value)=={'path','sha256'},'wrong root-gate descriptor')
    require(type(value['path']) is str and Path(value['path']).is_absolute(),'root-gate path not absolute')
    require(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}',value['sha256']) is not None,'root-gate digest invalid')
    return snapshot.json(value['path'],value['sha256'])


def root_scheduling_gate(snapshot, plan, path, digest, previous):
    require(type(digest) is str and re.fullmatch('[0-9a-f]{64}',digest) is not None,'root scheduling gate SHA required')
    require(Path(path).is_absolute() and Path(path).is_relative_to(CLOUD/'evidence'),'root gate must be explicit repository evidence')
    gate=snapshot.json(path,digest)
    keys={'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc','plan','launcher','recipe_sha256','expected_request_sha256','destinations','baseline_audit_absence','intervening_jobs','fresh_root_absence','proof_acceptance','full_port_complete'}
    require(type(gate) is dict and set(gate)==keys,'root scheduling gate fields differ')
    require(gate['schema']=='persistent_string_promotion_root_one_shot_schedule_v1' and gate['issuer']=='root','root-only scheduling gate required')
    require(gate['one_shot'] is True and gate['serial_slot_assigned'] is True and gate['all_intervening_jobs_listed'] is True,'root must explicitly assign latest one-shot slot')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'root gate selects another plan')
    require(type(gate['launcher']) is dict and gate['launcher'].get('path')==str(Path(__file__).absolute()) and set(gate['launcher'])=={'path','sha256'},'root gate selects another launcher')
    require(type(gate['launcher']['sha256']) is str and re.fullmatch('[0-9a-f]{64}',gate['launcher']['sha256']) is not None,'root launcher SHA invalid');snapshot.file(__file__,gate['launcher']['sha256'])
    require(gate['recipe_sha256']==plan['recipe']['sha256'] and gate['expected_request_sha256']==plan['expected_request_sha256'],'root gate recipe/request differs')
    require(same_json(gate['destinations'],{'build':str(BUILD),'log':str(LOG),'outer_evidence':str(OUT)}),'root gate destinations differ')
    baseline=plan['predecessors']['audit38403'];require(same_json(gate['baseline_audit_absence'],{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}),'root gate baseline differs')
    require(type(gate['intervening_jobs']) is list,'root later-job list is required')
    leaders=list(previous['leaders']);absent_pids=list(previous['required_absent_pids']);last=timestamp(previous['latest_absence_finished']);sessions=set()
    for job in gate['intervening_jobs']:
        require(type(job) is dict and set(job)=={'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs','unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed'},'later-job contract differs')
        require(job['all_command_receipts_listed'] is True,'root must enumerate every later command receipt')
        session=integer(job['session_id'],'later root session',positive=True);require(session not in sessions,'duplicate later session');sessions.add(session)
        exit_code=integer(job['exit_code'],'later root exit');require(exit_code in (0,1),'later-job exit outside reviewed scheduling contract')
        collection=descriptor(snapshot,job['collection']);outcome=descriptor(snapshot,job['outcome'])
        require(collection['schema']==job['collection_schema'] and outcome['schema']==job['outcome_schema'],'later terminal schema differs')
        integer(collection['session_id'],'later collected session',expected=session);integer(collection['arguments']['session_id'],'later collection argument',expected=session)
        require(collection['tool']=='write_stdin','later job was not explicitly collected');integer(collection['tool_result']['exit_code'],'later collected exit',expected=exit_code);integer(outcome['outer_exit_code'],'later outer exit',expected=exit_code)
        require(type(collection['tool_result']['chunk_id']) is str and collection['tool_result']['chunk_id'],'later collection chunk absent')
        require(type(collection['tool_result']['wall_time_seconds']) in (int,float) and 0<=collection['tool_result']['wall_time_seconds']<float('inf'),'invalid later collection duration')
        require(same_json(strict_json_loads(collection['tool_result']['output']),outcome),'later collected output differs');false_flags(collection,outcome)
        require(last<=timestamp(outcome['started_utc'])<=timestamp(outcome['finished_utc'])<=prefix_timestamp(collection['recorded_utc']),'later job chronology differs');last=prefix_timestamp(collection['recorded_utc'])
        require(type(job['receipt_refs']) is list and type(job['unrecorded_child_group_identity']) is bool,'later group record types differ')
        if job['receipt_refs']:
            require(job['unrecorded_child_group_identity'] is False,'recorded group marked unrecorded')
            for ref in job['receipt_refs']:
                receipt=descriptor(snapshot,ref);integer(receipt['schema'],'later runner schema',expected=1);integer(receipt['exit_code'],'later runner exit')
                require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped'),'later runner has no terminal status')
                require((receipt['exit_code']==0)==(receipt['status']=='command_passed_not_proof_accepted'),'later receipt status/exit differs')
                require(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=timestamp(outcome['finished_utc']),'later receipt chronology differs')
                validate_leader(receipt['leader']);leaders.append(receipt['leader']);false_flags(receipt)
        else:require(job['unrecorded_child_group_identity'] is True,'missing later receipt identity must be explicit')
        integer(job['launcher_pid'],'later launcher pid',positive=True);absent_pids.append(job['launcher_pid'])
    require(set(plan['root_gate_contract']['required_intervening_sessions'])<=sessions,'known intervening session remains uncollected')
    leader_union(leaders)
    absence=descriptor(snapshot,gate['fresh_root_absence'])
    require(absence['schema']=='persistent_string_promotion_root_one_shot_absence_v1','wrong root fresh absence schema');exact_leaders(absence['leaders'],leaders)
    require(type(absence['observations']) is list and len(absence['observations'])>0,'empty root absence');validate_absence(absence,leaders,len(absence['observations']))
    require(same_json(absence['groups'],sorted(row['pgrp'] for row in leaders)),'root absence groups differ')
    require(all(row['pid'] not in absent_pids for row in absence['observations']),'prior launcher PID observed in root absence')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=timestamp(gate['issued_utc']),'root gate issued before latest collection/absence')
    false_flags(gate,absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],'intervening_sessions':sorted(sessions),'leaders':leaders,'required_absent_pids':absent_pids,'root_assertion_scope':'Only root can attest complete intervening-job enumeration and assign this one-shot slot; no automatic readiness inference.','proof_acceptance':False,'full_port_complete':False}


def preflight(snapshot, linux_job, gate_path, gate_sha):
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    snapshot.file(__file__);recipe=verify_recipe(snapshot,plan)
    python=recipe['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(recipe['command_argv'][0]=='python3' and shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'selected Python identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(not any(env.get(key) for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM')),'unsupported Python/proof runtime override')
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan);gate=root_scheduling_gate(snapshot,plan,gate_path,gate_sha,previous)
    memory=linux_job.memory_sample();require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=11*1024**3,'actual headroom below11GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)};require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,LOG))
    for parent in (BUILD.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    bindings=snapshot.finish()
    scan=scan_groups(gate['leaders'])
    if any(row['pid'] in gate['required_absent_pids'] for row in scan['observations']):
        error=ValueError('prior launcher PID present in final live scan');error.scan_report=scan;raise error
    return plan,env,{'schema':'persistent_string_promotion_actual_launch_preflight_v3','recorded_utc':utc(),'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':gate,'prior_group_scan':scan,'source_modules':694,'expected_reuse':577,'expected_fresh':117,'memory':memory,'minimum_headroom_bytes':11*1024**3,'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,'command_argv':plan['command_argv'],'expected_request_sha256':plan['expected_request_sha256'],'original_live_origin_chain_delegated_to_frozen_producer':True,'proof_acceptance':False,'full_port_complete':False,'scope':'One-shot root scheduling only; collected preparation or audit does not confer proof or reusable-origin acceptance.'}


def main():
    optimization_guard()
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--root-scheduling-gate',type=Path,required=True);parser.add_argument('--root-scheduling-gate-sha256',required=True);args=parser.parse_args()
    snapshot_module,linux_job=load_helpers()
    global strict_json_loads,same_json
    strict_json_loads,same_json=snapshot_module.strict_json_loads,snapshot_module.same_json
    fresh((BUILD,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'persistent_string_promotion_outer_start_v3','recorded_utc':utc(),'launcher_pid':os.getpid(),'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False})
    started=utc();plan=None;child_exit=None
    try:
        plan,env,record=preflight(snapshot_module.Snapshot(),linux_job,args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,LOG))
        with LOG.open('x') as stream:
            child_exit=subprocess.call(plan['command_argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env);stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');outer_exit=child_exit;status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'persistent_string_promotion_outer_failure_v3','recorded_utc':utc(),'exception':traceback.format_exc(),'failed_group_scan':getattr(error,'scan_report',None),'producer_exit_code':child_exit,'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'persistent_string_promotion_actual_outer_outcome_v3','started_utc':started,'finished_utc':utc(),'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),'command_argv':None if plan is None else plan['command_argv'],'expected_request_sha256':None if plan is None else plan['expected_request_sha256'],'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)


if __name__=='__main__':main()
