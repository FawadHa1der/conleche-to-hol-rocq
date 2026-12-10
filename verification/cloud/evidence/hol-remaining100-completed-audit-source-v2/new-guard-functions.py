def exact(value, fields, label):
    require(type(value) is dict and set(value) == set(fields.split()), 'closed fields: '+label)

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def regular_reference(snapshot, ref, path=None):
    return reference(snapshot, ref, path)

def validate_absence(value, leaders, pids, earliest, latest, same_json):
    require(value['schema'] in ('hol_remaining100_recovered_root_absence_v1',
                              'hol_remaining100_completed_audit_root_absence_v2'), 'absence schema')
    false_flags(value)
    keys = [identity_key(row) for row in leaders]
    require(len(keys) == len(set(keys)) and len({row['pgrp'] for row in leaders}) == len(leaders),
            'ambiguous or repeated guarded group')
    require(sorted(identity_key(row) for row in value['leaders']) == sorted(keys), 'absence leader union')
    require(same_json(value['groups'], sorted(row['pgrp'] for row in leaders)), 'absence group list')
    for key in ('members', 'errors', 'disappeared'):
        require(same_json(value[key], []), 'incomplete absence '+key)
    rows = value['observations']
    require(type(rows) is list and bool(rows), 'empty absence observations')
    parsed = [parse_observation(row) for row in rows]
    require(len({row['pid'] for row in parsed}) == len(parsed), 'duplicate observation PID')
    require(all(row['pgrp'] not in value['groups'] and row['pid'] not in pids for row in parsed),
            'retained group or known launcher remains')
    require(earliest <= timestamp(value['started_utc']) <= timestamp(value['finished_utc']) <= latest,
            'absence chronology')

def validate_missing_collection(value, same_json):
    exact(value, 'schema recorded_utc original_session_id session_retrieval workspace_check '
          'resource_and_retained_status_check direct_tool_terminal_collected parent_exit_reobserved '
          'proof_acceptance full_port_complete', 'missing-session observation')
    require(value['schema'] == 'hol_remaining100_reconnect_tool_observations_v1', 'missing-session schema')
    require(type(value['original_session_id']) is int and value['original_session_id'] == 42729,
            'missing-session identity')
    require(same_json(value['session_retrieval'], {
        'tool':'write_stdin',
        'arguments':{'session_id':42729,'chars':'','yield_time_ms':1000,'max_output_tokens':2000},
        'result':{'status':'rejected','reason':'write_stdin failed: Unknown process id 42729'}}),
        'missing session is not a terminal collection')
    require(value['direct_tool_terminal_collected'] is False and value['parent_exit_reobserved'] is False,
            'invented direct collection or parent exit')
    false_flags(value)
    return timestamp(value['recorded_utc'])

def validate_peer(value, metadata_ref, snapshot, same_json):
    exact(value, 'schema reviewer recorded_utc source_review_passed blocking_findings checked_files '
          'root_metadata_observation direct_tool_terminal_collected parent_exit_reobserved admission_scope '
          'all106_receipts_metadata_verified known8_metadata_verified '
          'receipt_metadata_not_independent_command_reexecution proof_acceptance full_port_complete',
          'independent recovery review')
    require(value['schema'] == 'hol_remaining100_independent_recovery_review_v1', 'peer recovery schema')
    require(type(value['reviewer']) is str and value['reviewer'].strip() and value['reviewer'] != 'root',
            'separate recovery reviewer required')
    require(value['source_review_passed'] is True and same_json(value['blocking_findings'], []),
            'recovery metadata review did not pass')
    for key in ('all106_receipts_metadata_verified', 'known8_metadata_verified',
                'receipt_metadata_not_independent_command_reexecution'):
        require(value[key] is True, 'missing recovery review fact '+key)
    require(value['admission_scope'] == ADMISSION_SCOPE and
            value['direct_tool_terminal_collected'] is False and value['parent_exit_reobserved'] is False,
            'recovery peer claims ordinary collection or broader authority')
    require(same_json(value['root_metadata_observation'], metadata_ref), 'peer metadata anchor')
    require(type(value['checked_files']) is dict and
            value['checked_files'].get(metadata_ref['path']) == metadata_ref['sha256'], 'peer lacks metadata pin')
    for path, digest in value['checked_files'].items():
        snapshot.file(path, digest)
    false_flags(value)
    return timestamp(value['recorded_utc'])

def verify_receipt(snapshot, ref, began, ended, same_json, required_zero=False):
    receipt = reference(snapshot, ref)
    require(type(receipt['schema']) is int and receipt['schema'] == 1 and
            receipt['runner_sha256'] == RUNNER_SHA and receipt['scope'] == 'command execution evidence only',
            'guarded receipt origin')
    code = integer(receipt['exit_code'], 'receipt exit')
    require(receipt['status'] in ('command_passed_not_proof_accepted','command_failed','resource_stopped') and
            ((code == 0) == (receipt['status'] == 'command_passed_not_proof_accepted')), 'receipt terminal consistency')
    require(not required_zero or (code == 0 and receipt['failure'] is None), 'producer command did not pass')
    require(began <= timestamp(receipt['started_utc']) <= timestamp(receipt['finished_utc']) <= ended,
            'receipt interval')
    false_flags(receipt)
    leader(receipt['leader'])
    return receipt

def verify_later_jobs(snapshot, jobs, last, leaders, pids, same_json, strict_json_loads):
    require(type(jobs) is list, 'later jobs must be a list')
    sessions, receipts_seen = set(), set()
    for job in jobs:
        exact(job, 'session_id collection outcome launch_start receipt_refs all_command_receipts_listed '
              'unrecorded_child_group_identity', 'later completed job')
        session = integer(job['session_id'], 'later session', True)
        require(session != 42729 and session not in sessions, 'duplicate or producer later job')
        sessions.add(session)
        require(job['all_command_receipts_listed'] is True and job['unrecorded_child_group_identity'] is False,
                'later job has incomplete or unknown child evidence')
        collection = reference(snapshot, job['collection'])
        outcome = reference(snapshot, job['outcome'])
        start = reference(snapshot, job['launch_start'])
        require(collection['tool'] == 'write_stdin' and type(collection['session_id']) is int and
                collection['session_id'] == session and type(collection['arguments']['session_id']) is int and
                collection['arguments']['session_id'] == session, 'later terminal must be explicitly collected')
        result = collection['tool_result']
        code = integer(result['exit_code'], 'later collected exit')
        require(code in (0,1) and type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == code,
                'later terminal exit differs')
        require(type(result['chunk_id']) is str and result['chunk_id'] and
                type(result['wall_time_seconds']) in (int,float) and 0 <= result['wall_time_seconds'] < float('inf'),
                'later collection metadata')
        require(same_json(strict_json_loads(result['output']), outcome), 'later collected output differs')
        for record in (collection, outcome, start): false_flags(record)
        began, ended, collected = map(timestamp, (outcome['started_utc'], outcome['finished_utc'], collection['recorded_utc']))
        require(last <= began <= ended <= collected, 'later job chronology')
        last = collected
        pids.append(integer(start['launcher_pid'], 'later launcher', True))
        refs = job['receipt_refs']
        require(type(refs) is list and bool(refs), 'later zero-command or unsupported job requires a successor')
        for ref in refs:
            receipt = verify_receipt(snapshot, ref, began, ended, same_json)
            require(ref['path'] not in receipts_seen, 'repeated later receipt')
            receipts_seen.add(ref['path']); leaders.append(receipt['leader'])
    return last

def validate_recovery(snapshot, certificate, plan, same_json, strict_json_loads):
    exact(certificate, 'schema issuer session_id recorded_utc original_session_start missing_session_collection '
          'persisted_outer_outcome source_launcher producer_plan producer_result producer_ledger receipt_refs '
          'known_lower_bound root_metadata_observation independent_recovery_review fresh_absence '
          'direct_tool_terminal_collected parent_exit_reobserved all_recorded_commands_terminal '
          'receipt_exit_codes_all_zero admission_scope all_later_jobs_listed later_jobs '
          'all_known_launcher_pids proof_acceptance full_port_complete', 'root recovered session')
    require(certificate['schema'] == 'hol_remaining100_root_recovered_session_v1' and
            certificate['issuer'] == 'root' and type(certificate['session_id']) is int and
            certificate['session_id'] == 42729, 'exact recovered session authority')
    require(certificate['admission_scope'] == ADMISSION_SCOPE and
            certificate['direct_tool_terminal_collected'] is False and certificate['parent_exit_reobserved'] is False,
            'recovery cannot manufacture terminal collection or parent exit')
    for key in ('all_recorded_commands_terminal','receipt_exit_codes_all_zero','all_later_jobs_listed'):
        require(certificate[key] is True, 'incomplete root recovery assertion '+key)
    false_flags(certificate)
    require(same_json(certificate['source_launcher'], {'path':str(PRODUCER_LAUNCHER),'sha256':PRODUCER_LAUNCHER_SHA}) and
            same_json(certificate['producer_plan'], {'path':str(PRODUCER_PLAN),'sha256':PLAN_SHA}) and
            same_json(certificate['known_lower_bound'], {'path':str(LOWER),'sha256':LOWER_SHA}), 'recovered source origin')
    snapshot.file(PRODUCER_LAUNCHER, PRODUCER_LAUNCHER_SHA)
    start = reference(snapshot, certificate['original_session_start'], ORIGINAL_SESSION_START)
    require(start['schema'] == 'hol_remaining100_actual_outer_session_start_v6' and
            start['tool'] == 'exec_command' and type(start['tool_result']['session_id']) is int and
            start['tool_result']['session_id'] == 42729 and 'exit_code' not in start['tool_result'],
            'original session-start identity')
    false_flags(start)
    missing = reference(snapshot, certificate['missing_session_collection'], MISSING_COLLECTION)
    missing_time = validate_missing_collection(missing, same_json)
    outcome = reference(snapshot, certificate['persisted_outer_outcome'], PERSISTED_OUTCOME)
    require(outcome['schema'] == 'hol_remaining100_actual_outer_outcome_v6' and
            type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == 0 and
            type(outcome['producer_exit_code']) is int and outcome['producer_exit_code'] == 0 and
            outcome['status'] == 'producer_exited_zero_not_proof_accepted' and
            outcome['producer_plan_sha256'] == PLAN_SHA, 'retained producer outcome differs')
    require(same_json(outcome['command_argv'], plan['launch_argv']) and
            outcome['root_gate_path'] == str(BASE_GATE) and outcome['root_gate_sha256'] == BASE_GATE_SHA,
            'retained launch recipe or activation differs')
    false_flags(outcome)
    began, ended = timestamp(outcome['started_utc']), timestamp(outcome['finished_utc'])
    require(began <= ended <= missing_time, 'recovery predates retained outcome')
    result = reference(snapshot, certificate['producer_result'], BUILD/'remaining100-result.json')
    ledger = reference(snapshot, certificate['producer_ledger'], BUILD/'remaining100-ledger.json')
    require(result['status'] == 'fresh_remaining100_exact516_exports_and_state_extension_passed' and
            'exception' not in result and result['plan_sha256'] == PLAN_SHA and
            result['port_proof_acceptance'] is False and result['full_port_complete'] is False,
            'retained producer result differs')
    require(result['ledger_sha256'] == certificate['producer_ledger']['sha256'], 'ledger anchor mismatch')
    refs, commands = certificate['receipt_refs'], result['commands']
    require(type(refs) is list and type(commands) is list and len(refs) == len(commands) == len(plan['recipe']) == 106,
            'exact complete106 producer chain required')
    require(len({r['path'] for r in refs}) == 106, 'duplicate producer receipt')
    derived = [{'path':str(Path(row['attempt'])/'receipt.json'),'sha256':row['receipt_sha256']} for row in commands]
    require(same_json(refs, derived), 'ordered receipts differ from retained result')
    base = snapshot.json(BASE_GATE, BASE_GATE_SHA)
    old = reference(snapshot, base['fresh_root_absence'])
    leaders = list(old['leaders']); require(len(leaders) == 124, 'inherited124 group boundary')
    require(timestamp(base['issued_utc']) <= began, 'producer predates original gate')
    loaded = []
    for ref, entry, expected in zip(refs, commands, plan['recipe']):
        require(entry['label'] == expected['label'] and same_json(entry['command'], expected['command']) and
                Path(entry['attempt']).parent == EVIDENCE, 'producer command order or evidence root')
        receipt = verify_receipt(snapshot, ref, began, ended, same_json, required_zero=True)
        require(same_json(receipt['command'], expected['command']), 'actual receipt command differs from plan')
        leaders.append(receipt['leader']); loaded.append(receipt)
    lower = snapshot.json(LOWER, LOWER_SHA)
    require(lower['schema'] == 'hol_remaining100_root_recorded_command_lower_bound_v1' and
            lower['session_id'] == 42729 and lower['actual_recorded_commands_at_least'] == 8 and
            len(lower['command_receipts']) == 8 and
            lower['partial_observation_not_terminal_collection_or_complete_receipt_list'] is True and
            lower['precommand_zero_receipt_description_incompatible_with_observed_history'] is True,
            'known-eight lower-bound origin')
    pairs = {(ref['path'],ref['sha256']):row for ref,row in zip(refs,loaded)}
    for known in lower['command_receipts']:
        key = (known['path'],known['sha256']); require(key in pairs, 'known receipt omitted or replaced')
        require(all(same_json(known[name],pairs[key][name]) for name in ('command','leader','started_utc','finished_utc')),
                'known receipt metadata changed')
    metadata = reference(snapshot, certificate['root_metadata_observation'])
    exact(metadata, 'schema issuer recorded_utc scope input_refs input_observations ordered_command_receipts '
          'producer_result producer_ledger outer_outcome expected_command_count actual_command_count '
          'known_lower_bound all106_receipts_complete known8_exact_subset receipt_file_membership_complete '
          'all_inputs_reread_unchanged direct_tool_terminal_collected parent_exit_reobserved proof_acceptance '
          'full_port_complete', 'root metadata observation')
    require(metadata['schema'] == 'hol_remaining100_root_metadata_observation_v1' and metadata['issuer'] == 'root' and
            metadata['scope'] == 'retained_metadata_after_lost_tool_session_only' and
            metadata['direct_tool_terminal_collected'] is False and metadata['parent_exit_reobserved'] is False,
            'metadata observation scope')
    for key in ('all106_receipts_complete','known8_exact_subset','receipt_file_membership_complete','all_inputs_reread_unchanged'):
        require(metadata[key] is True, 'missing complete metadata fact '+key)
    for key in ('expected_command_count','actual_command_count'):
        require(type(metadata[key]) is int and metadata[key] == 106, 'metadata count')
    false_flags(metadata)
    require(type(metadata['input_refs']) is dict and bool(metadata['input_refs']), 'metadata source and input pins')
    for path, digest in metadata['input_refs'].items(): snapshot.file(path, digest)
    observed = metadata['ordered_command_receipts']
    require(type(observed) is list and len(observed) == 106, 'metadata ordered106')
    for ref, entry, receipt, row in zip(refs, commands, loaded, observed):
        require(row['path'] == ref['path'] and row['sha256'] == ref['sha256'] and row['label'] == entry['label'] and
                all(same_json(row[k],receipt[k]) for k in ('command','leader','started_utc','finished_utc','status','exit_code')),
                'metadata receipt row differs')
    for name in ('producer_result','producer_ledger','known_lower_bound'):
        require(same_json(metadata[name], certificate[name]), 'metadata descriptor differs: '+name)
    require(same_json(metadata['outer_outcome'], certificate['persisted_outer_outcome']), 'metadata outcome descriptor differs')
    for ref in [*refs, certificate['producer_result'], certificate['producer_ledger'], certificate['persisted_outer_outcome'],
                certificate['source_launcher'], certificate['producer_plan'], certificate['known_lower_bound'],
                certificate['original_session_start'], certificate['missing_session_collection']]:
        require(metadata['input_refs'].get(ref['path']) == ref['sha256'], 'metadata did not bind selected input')
    peer = reference(snapshot, certificate['independent_recovery_review'])
    peer_time = validate_peer(peer, certificate['root_metadata_observation'], snapshot, same_json)
    for path, digest in metadata['input_refs'].items():
        require(peer['checked_files'].get(path) == digest, 'peer omitted a metadata input')
    require(missing_time <= timestamp(metadata['recorded_utc']) <= peer_time <= timestamp(certificate['recorded_utc']),
            'metadata/review/certificate chronology')
    pids = certificate['all_known_launcher_pids']
    require(type(pids) is list and bool(pids) and all(type(p) is int and p > 0 for p in pids) and
            len(pids) == len(set(pids)) and 230419 in pids, 'complete unique known launcher PID assertion')
    require(all(job['launcher_pid'] in pids for job in base['intervening_jobs']), 'preserved immediate launcher omitted')
    pids = list(pids)
    last = verify_later_jobs(snapshot, certificate['later_jobs'], ended, leaders, pids, same_json, strict_json_loads)
    require(set(pids) <= set(certificate['all_known_launcher_pids']), 'later launcher omitted from all-known list')
    absence = reference(snapshot, certificate['fresh_absence'])
    validate_absence(absence, leaders, pids, max(last,peer_time), timestamp(certificate['recorded_utc']), same_json)
    return {'leaders':leaders,'required_absent_pids':pids,'certificate_utc':certificate['recorded_utc'],
            'producer_result':certificate['producer_result'],'producer_ledger':certificate['producer_ledger'],
            'producer_receipt_count':106,'later_job_count':len(certificate['later_jobs']),
            'direct_tool_terminal_collected':False,'parent_exit_reobserved':False,'admission_scope':ADMISSION_SCOPE}

def validate_activation(snapshot, activation, same_json, strict_json_loads, now):
    exact(activation, 'schema issuer one_shot serial_slot_assigned all_jobs_since_recovery_listed issued_utc recipe guard '
          'root_source_review recovery_certificate baseline_activation producer_plan fresh_absence resource_policy '
          'report proof_acceptance full_port_complete', 'audit activation')
    require(activation['schema'] == 'hol_remaining100_completed_audit_root_activation_v2' and activation['issuer'] == 'root',
            'root audit activation required')
    for key in ('one_shot','serial_slot_assigned','all_jobs_since_recovery_listed'):
        require(activation[key] is True, 'root must assign one-shot complete slot')
    false_flags(activation)
    issued = timestamp(activation['issued_utc'])
    require(0 <= (now-issued).total_seconds() <= 120, 'stale or future audit activation')
    require(same_json(activation['resource_policy'], POLICY) and activation['report'] == str(REPORT), 'policy/report differs')
    recipe = reference(snapshot, activation['recipe'], RECIPE)
    require(recipe['schema'] == 'hol_remaining100_completed_audit_launch_recipe_v2' and
            recipe['execution_authorization'] is False and recipe['launchable'] is False and
            same_json(recipe['resource_policy'], POLICY) and recipe['report'] == str(REPORT), 'inert recipe differs')
    require(same_json(activation['guard'], recipe['guard']) and activation['guard']['path'] == str(Path(__file__).absolute()),
            'guard binding differs')
    snapshot.file(activation['guard']['path'], activation['guard']['sha256'])
    review = reference(snapshot, activation['root_source_review'])
    require(review['schema'] == 'hol_remaining100_completed_audit_root_source_review_v2' and
            review['source_review_passed'] is True and same_json(review['blocking_findings'], []) and
            review['execution_authorization'] is False, 'separate root source review required')
    false_flags(review)
    for ref in (activation['recipe'], activation['guard']):
        require(review['checked_files'].get(ref['path']) == ref['sha256'], 'source review lacks guard or recipe pin')
    for name, digest in PURE_PINS.items():
        require(review['checked_files'].get(str(CLOUD/(name+'.py'))) == digest, 'source review lacks local helper')
    for path, digest in review['checked_files'].items(): snapshot.file(path, digest)
    require(same_json(activation['baseline_activation'], {'path':str(BASE_GATE),'sha256':BASE_GATE_SHA}) and
            same_json(activation['producer_plan'], {'path':str(PRODUCER_PLAN),'sha256':PLAN_SHA}), 'wrong producer origin')
    plan = reference(snapshot, activation['producer_plan'])
    recovery = reference(snapshot, activation['recovery_certificate'], RECOVERY_CERTIFICATE)
    context = validate_recovery(snapshot, recovery, plan, same_json, strict_json_loads)
    absence = reference(snapshot, activation['fresh_absence'])
    validate_absence(absence, context['leaders'], context['required_absent_pids'],
                     timestamp(context['certificate_utc']), issued, same_json)
    return context

def write_record(path, value):
    with path.open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True, allow_nan=False)
        stream.write('\n'); stream.flush(); os.fsync(stream.fileno())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--activation', required=True); parser.add_argument('--activation-sha256', required=True)
    args = parser.parse_args()
    require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and
            sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized Python -I -B required')
    require(Path(sys.executable).resolve(strict=True) == PYTHON, 'selected interpreter differs')
    regular_bytes(PYTHON, PYTHON_SHA)
    for name,value in os.environ.items():
        require(not value or not(name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE',
                'COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or
                name.startswith(('LD_','DYLD_'))), 'active runtime override '+name)
    buffers = {name:regular_bytes(CLOUD/(name+'.py'),digest) for name,digest in PURE_PINS.items()}
    pure = load_pure_buffers(buffers)
    require(not os.path.lexists(OUT) and OUT.parent.resolve(strict=True) == OUT.parent, 'fresh audit directory required')
    OUT.mkdir()
    try:
        snapshot = pure.Snapshot()
        require(type(args.activation) is str and str(Path(args.activation)) == args.activation and
                Path(args.activation).is_relative_to(CLOUD/'evidence') and Path(args.activation) != CLOUD/'evidence',
                'canonical repository-evidence activation required')
        activation = reference(snapshot, {'path':args.activation,'sha256':args.activation_sha256})
        context = validate_activation(snapshot, activation, pure.same_json, pure.strict_json_loads,
                                      datetime.datetime.now(datetime.timezone.utc))
        for name,digest in PURE_PINS.items(): snapshot.file(CLOUD/(name+'.py'),digest)
        observations = snapshot.finish()
        # Resource and process admission are observed after all input checks.
        memory = sys.modules['linux_job'].memory_sample()
        require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes'] >= 9*1024**3,
                'measured headroom below 2GiB cap plus 7GiB reserve')
        disk = shutil.disk_usage(ROOT).free
        require(type(disk) is int and disk >= 4*1024**3, 'actual free disk below4GiB')
        groups = scan_groups(context['leaders'])
        require(all(row['pid'] not in context['required_absent_pids'] for row in groups['observations']),
                'known prior launcher remains in final scan')
        write_record(ADMISSION, {'schema':'hol_remaining100_completed_audit_admission_v2','recorded_utc':utc(),
            'activation':{'path':args.activation,'sha256':args.activation_sha256},'recovery':context,
            'input_pins':snapshot.files,'terminal_input_observations':observations,'memory':memory,
            'disk_free_bytes':disk,'final_prior_group_scan':groups,'resource_policy':POLICY,
            'proof_acceptance':False,'full_port_complete':False})
        sys.argv = [str(CLOUD/(AUDITOR+'.py')),'--build-dir',str(BUILD),'--evidence',str(EVIDENCE),'--report',str(REPORT)]
        exec(compile(buffers[AUDITOR],str(CLOUD/(AUDITOR+'.py')),'exec',dont_inherit=True,optimize=0),
             {'__name__':'__main__','__file__':str(CLOUD/(AUDITOR+'.py'))})
        # No filesystem callback, input reread or import after auditor.main.
    except BaseException as error:
        write_record(OUT/'guard-failure.json', {'schema':'hol_remaining100_completed_audit_guard_failure_v2',
            'recorded_utc':utc(),'exception':type(error).__name__+': '+str(error),
            'prior_group_scan':error.report if isinstance(error,GroupScanRefusal) else None,
            'proof_acceptance':False,'full_port_complete':False})
        raise
