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
    require(type(digest) is str and re.fullmatch('[0-9a-f]{64}',digest) is not None,'root scheduling gate SHA required')
    path=canonical_gate_path(snapshot,path)
    gate=snapshot.json(path,digest)
    keys={'schema','issuer','one_shot','serial_slot_assigned','all_intervening_jobs_listed','issued_utc','plan','launcher','recipe_sha256','expected_request_sha256','concrete_recipe','command_argv','resource_contract','destinations','baseline_preservation_absence','intervening_jobs','fresh_root_absence','proof_acceptance','full_port_complete'}
    require(type(gate) is dict and set(gate)==keys,'root scheduling gate fields differ')
    require(gate['schema']=='persistent_string_promotion_root_one_shot_schedule_v2' and gate['issuer']=='root','root-only scheduling gate required')
    require(gate['one_shot'] is True and gate['serial_slot_assigned'] is True and gate['all_intervening_jobs_listed'] is True,'root must explicitly assign latest one-shot slot')
    require(same_json(gate['plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'root gate selects another plan')
    require(type(gate['launcher']) is dict and gate['launcher'].get('path')==str(Path(__file__).absolute()) and set(gate['launcher'])=={'path','sha256'},'root gate selects another launcher')
    require(type(gate['launcher']['sha256']) is str and re.fullmatch('[0-9a-f]{64}',gate['launcher']['sha256']) is not None,'root launcher SHA invalid');snapshot.file(__file__,gate['launcher']['sha256'])
    require(gate['recipe_sha256']==plan['recipe']['sha256'] and gate['expected_request_sha256']==plan['expected_request_sha256'],'root gate recipe/request differs')
    require(same_json(gate['concrete_recipe'],plan['concrete_recipe']) and same_json(gate['command_argv'],plan['command_argv']) and same_json(gate['resource_contract'],plan['resource_contract']),'root gate concrete argv/resources differ')
    require(same_json(gate['destinations'],{'build':str(BUILD),'log':str(LOG),'outer_evidence':str(OUT)}),'root gate destinations differ')
    baseline=plan['predecessors']['preservation2664'];require(same_json(gate['baseline_preservation_absence'],{'path':baseline['absence'],'sha256':baseline['pins'][baseline['absence']]}),'root gate baseline differs')
    require(type(gate['intervening_jobs']) is list,'root later-job list is required')
    leaders=list(previous['leaders']);absent_pids=list(previous['required_absent_pids']);last=timestamp(previous['latest_absence_finished']);sessions=set()
    for job in gate['intervening_jobs']:
        require(type(job) is dict and set(job)=={'session_id','collection','outcome','collection_schema','outcome_schema','exit_code','receipt_refs','unrecorded_child_group_identity','launcher_pid','all_command_receipts_listed','actual_command_count','root_precommand_diagnosis'},'later-job contract differs')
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
        integer(job['actual_command_count'],'actual later command count');require(job['actual_command_count']==len(job['receipt_refs']),'later actual command/receipt count differs')
        if job['receipt_refs']:
            require(job['root_precommand_diagnosis']is None,'started job also claims precommand refusal')
            require(job['unrecorded_child_group_identity'] is False,'recorded group marked unrecorded')
            for ref in job['receipt_refs']:
                receipt=descriptor(snapshot,ref);integer(receipt['schema'],'later runner schema',expected=1);integer(receipt['exit_code'],'later runner exit')
                require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','later receipt wrong runner scope')
                require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped'),'later runner has no terminal status')
                require((receipt['exit_code']==0)==(receipt['status']=='command_passed_not_proof_accepted'),'later receipt status/exit differs')
                require(timestamp(outcome['started_utc'])<=timestamp(receipt['started_utc'])<=timestamp(receipt['finished_utc'])<=timestamp(outcome['finished_utc']),'later receipt chronology differs')
                validate_leader(receipt['leader']);leaders.append(receipt['leader']);false_flags(receipt)
        else:
            require(job['unrecorded_child_group_identity']is True and exit_code==1,'zero-receipt boundary must be an explicit failed precommand refusal')
            precommand_refusal(snapshot,job['root_precommand_diagnosis'],job)
        integer(job['launcher_pid'],'later launcher pid',positive=True);absent_pids.append(job['launcher_pid'])
    require(set(plan['root_gate_contract']['required_intervening_sessions'])<=sessions,'known intervening session remains uncollected')
    leader_union(leaders)
    absence=descriptor(snapshot,gate['fresh_root_absence'])
    require(absence['schema']=='persistent_string_promotion_root_one_shot_absence_v2','wrong root fresh absence schema');exact_leaders(absence['leaders'],leaders)
    require(type(absence['observations']) is list and len(absence['observations'])>0,'empty root absence');validate_absence(absence,leaders,len(absence['observations']))
    require(same_json(absence['groups'],sorted(row['pgrp'] for row in leaders)),'root absence groups differ')
    require(all(row['pid'] not in absent_pids for row in absence['observations']),'prior launcher PID observed in root absence')
    require(last<=timestamp(absence['started_utc'])<=timestamp(absence['finished_utc'])<=timestamp(gate['issued_utc']),'root gate issued before latest collection/absence')
    false_flags(gate,absence)
    return {'gate':{'path':str(path),'sha256':digest},'issued_utc':gate['issued_utc'],'intervening_sessions':sorted(sessions),'leaders':leaders,'required_absent_pids':absent_pids,'root_assertion_scope':'Only root can attest complete intervening-job enumeration and assign this one-shot slot; no automatic readiness inference.','proof_acceptance':False,'full_port_complete':False}
