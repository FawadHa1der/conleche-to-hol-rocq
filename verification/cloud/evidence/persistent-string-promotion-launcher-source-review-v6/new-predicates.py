def preservation_boundary2664(snapshot, plan, previous):
    """Root-retained completed boundary; archived generations are descriptors only."""
    gate=plan['predecessors']['preservation2664']
    for path,digest in gate['pins'].items():snapshot.file(path,digest)
    collection,outcome=collected_pair(snapshot,gate['collection'],gate['pins'][gate['collection']],gate['outcome'],gate['pins'][gate['outcome']],2664,0,'promotion_generation3_preservation_outer_session_collection_v1','promotion_generation3_preservation_outer_outcome_v1')
    receipt=snapshot.json(gate['receipt'],gate['pins'][gate['receipt']]);initial=snapshot.json(gate['request'],gate['pins'][gate['request']]);terminal=snapshot.json(gate['terminal'],gate['pins'][gate['terminal']]);absence=snapshot.json(gate['absence'],gate['pins'][gate['absence']])
    for row in (receipt,initial):integer(row['schema'],'2664 runner schema',expected=1)
    integer(receipt['exit_code'],'2664 runner exit',expected=0)
    require(receipt['status']==outcome['runner_status']=='command_passed_not_proof_accepted' and receipt['failure'] is None,'2664 not passed preservation')
    require(receipt['runner_sha256']==RUNNER_SHA and receipt['scope']=='command execution evidence only','2664 wrong runner')
    require('stop_action' not in receipt and 'emergency_stop' not in receipt,'2664 resource stop')
    require(initial['status']=='not_started' and initial['exit_code']is None and initial['failure']is None,'2664 initial request differs')
    for key in ('command','cwd','inputs','expected_outputs','executable','runner_sha256','policy','started_utc','proof_acceptance','full_port_complete'):
        require(same_json(receipt[key],initial[key]),'2664 request/receipt mismatch: '+key)
    require(same_json(receipt['command'],gate['expected_argv']) and same_json(outcome['command_argv'],gate['expected_argv']) and receipt['cwd']==str(ROOT),'2664 command identity differs')
    for field,expected in (('policy','receipt_policy'),('inputs','receipt_inputs'),('outputs','receipt_outputs'),('expected_outputs','receipt_expected_outputs'),('evidence_files','raw_evidence_sha256')):
        require(same_json(receipt[field],gate[expected]),'2664 receipt descriptor differs: '+field)
    require(terminal['schema']=='promotion_generation3_preservation_root_observation_v1' and absence['schema']=='promotion_generation3_preservation_terminal_absence_v1','2664 terminal/absence schema differs')
    integer(terminal['session_id'],'2664 diagnosed session',expected=2664);integer(terminal['outer_exit_code'],'2664 diagnosed exit',expected=0)
    require(terminal['whole_generation_preservation_verified']is True and terminal['usable_as_origin']is False and outcome['usable_as_origin']is False,'2664 preservation not an origin')
    require(same_json(terminal['receipt'],gate['receipt_identity']) and same_json(absence['receipt'],gate['receipt_identity']) and outcome['receipt_sha256']==gate['receipt_identity']['sha256']==gate['pins'][gate['receipt']] and str(Path(outcome['attempt'])/'receipt.json')==gate['receipt_identity']['path'],'2664 receipt identity differs')
    for name,digest in receipt['evidence_files'].items():require(gate['pins'][str(Path(gate['receipt']).with_name(name))]==digest,'2664 raw evidence pin differs')
    require(same_json(absence['leader'],receipt['leader']),'2664 last leader differs')
    leaders=gate['leaders'];require(type(leaders)is list and len(leaders)==124,'2664 full124 leaders required');exact_leaders(absence['leaders'],leaders)
    inherited=leader_union(previous['leaders']);current=leader_union(leaders)
    require(all(pid in current and same_json(current[pid],leader)for pid,leader in inherited.items()),'2664 omits/changes a checked historical leader')
    require(receipt['leader']['pid']in current and same_json(current[receipt['leader']['pid']],receipt['leader']),'2664 last receipt group absent')
    validate_absence(absence,leaders,gate['observation_count']);require(same_json(absence['groups'],sorted(row['pgrp']for row in leaders)),'2664 group vector differs')
    integer(absence['launcher_pid'],'2664 launcher pid',positive=True)
    require(absence['launcher_pid']==gate['launcher_pid'] and absence['launcher_pid_absent']is True,'2664 launcher identity differs')
    absent_pids=previous['required_absent_pids']+[absence['launcher_pid']]
    require(all(row['pid']not in absent_pids for row in absence['observations']),'historical launcher observed at2664 boundary')
    times=[timestamp(previous['latest_absence_finished']),timestamp(outcome['started_utc']),timestamp(receipt['started_utc']),timestamp(receipt['finished_utc']),timestamp(outcome['finished_utc']),prefix_timestamp(collection['recorded_utc']),timestamp(absence['started_utc']),timestamp(absence['finished_utc']),timestamp(terminal['recorded_utc'])]
    require(times==sorted(times),'2664 terminal/absence chronology differs');false_flags(receipt,initial,terminal,absence)
    return {**previous,'preservation2664':{'collection':collection,'outcome':outcome,'root_observation':terminal,'proof_acceptance':False,'usable_as_origin':False},'leaders':leaders,'required_absent_pids':absent_pids,'latest_absence_finished':absence['finished_utc']}


def predecessors(snapshot,plan):
    return preservation_boundary2664(snapshot,plan,historical_predecessors(snapshot,plan))


def verify_recipe(snapshot,plan):
    recipe=snapshot.json(plan['recipe']['path'],plan['recipe']['sha256']);peer=snapshot.json(plan['independent_recipe_review']['path'],plan['independent_recipe_review']['sha256']);review=snapshot.json(plan['root_recipe_review']['path'],plan['root_recipe_review']['sha256']);concrete=snapshot.json(plan['concrete_recipe']['path'],plan['concrete_recipe']['sha256'])
    require(recipe['schema']=='persistent_string_promotion_partial583_launch_candidate_v4','wrong V4 recipe')
    require(review['schema']=='persistent_string_promotion_launch_root_source_review_v4' and review['source_review_passed']is True and review['current_runtime_or_origin_artifacts_reverified_by_this_review']is False,'wrong root V4 source review')
    require(peer['schema']=='persistent_string_promotion694_v4_independent_launch_recipe_review_v1' and peer['source_review_pass']is True and peer['candidate_sha256']==plan['recipe']['sha256'],'wrong peer V4 source review')
    for record in (recipe,peer,review,concrete):require(record['execution_authorization']is False,'source recipe claims authorization')
    require(recipe['actual_job_started']is False and recipe['proof_tools_executed']is False and peer['actual_origin_artifact_or_archive_replay']is False and peer['outer_launcher_approved']is False,'source record claims actual/outer clearance')
    integer(peer['actual_jobs_launched'],'peer actual jobs',expected=0);false_flags(recipe,peer,review,concrete)
    integer(review['checked_inputs'],'root current inputs',expected=986);require(len(review['checked_files'])==986,'wrong root current map')
    for path,digest in review['checked_files'].items():
        p=Path(path);snapshot.file(p if p.is_absolute()else ROOT/p,digest)
    for key in ('all_resources_and_original_verifier_unchanged','exact694_modules6675_edges','known_failed_generations_not_reused','original583_only_577_reuse117_fresh','separate_outer_source_review_and_latest_root_gate_required','source_recipe_not_actual_compilation_or_kernel_acceptance'):
        require(review[key]is True,'root V4 scope differs: '+key)
    request=recipe['outer_request_expected'];require(same_json(recipe['command_argv'],plan['command_argv']) and recipe['cwd']==str(ROOT),'V4 literal producer argv differs')
    require(request['build']==str(BUILD) and recipe['driver_sha256']==plan['driver_sha256'],'V4 build/driver differs')
    encoded=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();digest=hashlib.sha256(encoded).hexdigest()
    require(digest==recipe['outer_request_expected_sha256']==review['expected_request_sha256']==peer['expected_request_sha256']==plan['expected_request_sha256'],'V4 exact request differs')
    require(same_json(request['resource_contract'],plan['resource_contract']) and same_json(recipe['resource_contract'],plan['resource_contract']),'V4 resource contract differs')
    require(request['partial_result_sha256']==recipe['partial_certificate_sha256']==plan['partial_certificate_sha256'],'original583 origin differs')
    snapshot.file(request['partial_result'],plan['partial_certificate_sha256']);snapshot.file(recipe['command_argv'][1],plan['driver_sha256']);snapshot.file(request['plan'],recipe['plan_sha256']);snapshot.file(request['source_pins'],recipe['source_pins_sha256'])
    for record,key in ((recipe,'source_modules'),(peer,'module_count')):integer(record[key],'module count',expected=694)
    for record in (recipe,peer):integer(record['import_edges'],'import edges',expected=6675)
    integer(recipe['expected_reuse'],'original reuse',expected=577);integer(recipe['expected_compile'],'fresh compiles',expected=117);integer(peer['expected_original_reuse'],'peer original reuse',expected=577);integer(peer['expected_fresh_compile'],'peer fresh compiles',expected=117)
    require(concrete['schema']=='persistent_string_promotion_v4_inert_recipe_v1' and concrete['ready']is False and concrete['serial_slot_assigned']is False and concrete['outer_launcher_created']is False and concrete['fresh_paths_inspected_or_created']is False,'concrete recipe scope differs')
    require(same_json(concrete['producer_argv'],plan['command_argv']) and concrete['cwd']==str(ROOT) and concrete['fresh_build']==str(BUILD) and concrete['proposed_outer_log']==str(LOG),'concrete recipe argv/path differs')
    require(same_json(concrete['producer'],{'path':recipe['command_argv'][1],'sha256':plan['driver_sha256']}) and same_json(concrete['plan'],{'path':request['plan'],'sha256':recipe['plan_sha256']}) and same_json(concrete['pins'],{'path':request['source_pins'],'sha256':recipe['source_pins_sha256']}),'concrete producer/control descriptors differ')
    require(same_json(concrete['expected_request'],{'path':str(ROOT/recipe['outer_request_expected_file']),'sha256':digest}) and same_json(concrete['environment'],{'PYTHONDONTWRITEBYTECODE':'1'}) and same_json(concrete['python_historical_identity'],recipe['python']),'concrete request/environment identity differs')
    require(same_json(snapshot.json(concrete['expected_request']['path'],digest),request),'expected request bytes decode differently')
    return recipe


def precommand_refusal(snapshot,descriptor_value,job):
    diagnosis=descriptor(snapshot,descriptor_value)
    fields={'schema','issuer','session_id','outer_collection','outer_outcome','launcher_pid','actual_commands_started','actual_command_receipts','child_group_identity','precommand_refusal','proof_acceptance','full_port_complete'}
    require(type(diagnosis)is dict and set(diagnosis)==fields and diagnosis['schema']=='persistent_string_promotion_root_precommand_refusal_v1' and diagnosis['issuer']=='root','explicit root precommand diagnosis required')
    integer(diagnosis['session_id'],'refusal session',expected=job['session_id']);integer(diagnosis['launcher_pid'],'refusal launcher',expected=job['launcher_pid']);integer(diagnosis['actual_commands_started'],'refusal commands',expected=0)
    require(same_json(diagnosis['outer_collection'],job['collection']) and same_json(diagnosis['outer_outcome'],job['outcome']),'refusal does not bind exact collected terminal')
    require(same_json(diagnosis['actual_command_receipts'],[]) and diagnosis['child_group_identity']is None and diagnosis['precommand_refusal']is True,'refusal invents/omits a started command')
    false_flags(diagnosis);return diagnosis
