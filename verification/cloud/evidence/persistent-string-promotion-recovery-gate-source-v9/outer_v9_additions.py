"""Shared pure accounting predicate; Snapshot retains all physical observations."""
V9_PYTHON_ALIAS='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
V9_PYTHON_CANONICAL='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
V9_PYTHON_SHA='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'

def v9_validate_observed_input_closure(snapshot, canonical_gate, input_refs):
    """Account for the one historical alias without rewriting observed or input maps.

    Actual callers supply the real Snapshot: bind/paths and later finish retain
    lexical, target, ancestor and file identity checks. A retained pure caller
    models those labels only and makes no physical identity observation claim.
    """
    require(type(snapshot.files) is dict and type(input_refs) is dict,'complete observed and input maps')
    observed=dict(snapshot.files)
    for path,digest in observed.items():
        require(type(path) is str and Path(path).is_absolute() and str(Path(path))==path
                and '..' not in Path(path).parts,'canonical observed input spelling')
        if path==str(canonical_gate):
            continue  # Existing gate-file exception; the gate must not hash itself.
        lexical,resolved=snapshot.bind(path)
        require(str(lexical)==path,'observed lexical binding changed')
        accounted=path
        if path==V9_PYTHON_ALIAS:
            require(str(resolved)==V9_PYTHON_CANONICAL and digest==V9_PYTHON_SHA
                    and observed.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and input_refs.get(V9_PYTHON_CANONICAL)==V9_PYTHON_SHA
                    and V9_PYTHON_ALIAS not in input_refs,'fixed Python alias target/hash/canonical pin')
            accounted=V9_PYTHON_CANONICAL
        else:
            require(str(resolved)==path,'unrecognized observed input alias')
        require(input_refs.get(accounted)==digest,
                'V9 finite map omits preimport, source, recipe or replayed historical input: '+path)


# Additive fragment after every unchanged V6 definition and before the V7 footer.
V7_PLAN = CLOUD / 'persistent-string-promotion-launcher-candidate-v9.json'
V7_PLAN_SHA = '831a1f7c4a006b1d4154106467646d20b210e4f4c0cf235d60b64c6640296a4a'


def v7_checked_frame(gate_path, gate_sha):
    frame=globals().get('_V7_CHECKED_FRAME')
    require(type(frame) is dict and set(frame)=={'gate_path','gate_sha256','modules','bound','source_refs'},
            'V7 requires the reviewed exact-buffer guard handoff')
    require(frame['gate_path']==gate_path and frame['gate_sha256']==gate_sha,'V7 handoff gate differs')
    require(type(frame['modules']) is dict and set(frame['modules'])=={'recovery','post','peer','capture'},'complete V7 checked module set')
    return frame


def preflight_v7(snapshot,linux_job,gate_path,gate_sha):
    frame=v7_checked_frame(gate_path,gate_sha)
    v7plan=snapshot.json(V7_PLAN,V7_PLAN_SHA)
    require(v7plan['schema']=='persistent_string_promotion_recovery_source_plan_v9' and
            same_json(v7plan['base_plan'],{'path':str(PLAN),'sha256':PLAN_SHA}),'V7 source plan/base binding')
    for key in ('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        require(v7plan[key] is False,'source plan cannot grant actual authority')
    require(v7plan['ready'] is False and all(value is None for value in v7plan['actual_anchors'].values()),'source plan actual anchors must remain null')
    source_memory=linux_job.memory_sample()
    require(type(source_memory['effective_headroom_bytes']) is int and source_memory['effective_headroom_bytes']>=11*1024**3,
            'actual headroom below11GiB before finite recovery rereads')
    # Include the complete preimport guard closure in the final Snapshot.finish.
    for path,(digest,_) in frame['bound'].inputs.items():snapshot.file(path,digest)
    for path,digest in v7plan['source_inputs'].items():snapshot.file(path,digest)
    plan=snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items():snapshot.file(path,digest)
    snapshot.file(__file__);recipe=verify_recipe(snapshot,plan)
    python=recipe['python'];env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(recipe['command_argv'][0]=='python3' and shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'selected Python identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(not any(env.get(key) for key in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM')),'unsupported Python/proof runtime override')
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan)
    canonical=canonical_gate_path(snapshot,gate_path);gate=snapshot.json(canonical,gate_sha)
    expected={'plan':{'path':str(V7_PLAN),'sha256':V7_PLAN_SHA},'guard':frame['source_refs']['guard'],
              'launcher':frame['source_refs']['outer']}
    for key,value in expected.items():require(same_json(gate[key],value),'V7 selected code differs: '+key)
    require(gate['launcher']['path']==str(Path(__file__).absolute()),'V7 running outer path differs')
    require(type(gate['input_refs']) is dict,'complete explicit V7 input map')
    v9_validate_observed_input_closure(snapshot, canonical, gate['input_refs'])
    result=frame['modules']['recovery']['validate'](snapshot,frame['bound'],gate,{'path':str(canonical),'sha256':gate_sha},
                                                   v7plan,plan,previous,globals(),frame['modules'])
    memory=linux_job.memory_sample();require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=11*1024**3,'actual headroom below11GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)};require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,LOG))
    for parent in (BUILD.parent,LOG.parent,OUT.parent):snapshot.bind(parent)
    age=(timestamp(utc())-timestamp(gate['issued_utc'])).total_seconds()
    require(0<=age<=120,'V7 root one-shot gate is future-dated or older than120seconds')
    frame['bound'].finish()
    bindings=snapshot.finish()
    scan=scan_groups(result['leaders'])
    if any(row['pid'] in result['required_absent_pids'] for row in scan['observations']):
        error=ValueError('prior launcher PID present in final live scan');error.scan_report=scan;raise error
    return plan,env,{'schema':'persistent_string_promotion_recovery_launch_preflight_v7','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'root_scheduling_gate':result,
        'prior_group_scan':scan,'source_modules':694,'expected_reuse':577,'expected_fresh':117,
        'source_admission_memory':source_memory,'memory':memory,'minimum_headroom_bytes':11*1024**3,
        'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,'command_argv':plan['command_argv'],
        'expected_request_sha256':plan['expected_request_sha256'],'original_live_origin_chain_delegated_to_frozen_producer':True,
        'proof_acceptance':False,'full_port_complete':False,
        'scope':'Dedicated root recovery scheduling only; original42729 terminal remains lost; audit/capture/peer disposition grants no proof or reusable-origin acceptance.'}


def main_v7():
    optimization_guard()
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('--root-scheduling-gate',required=True);parser.add_argument('--root-scheduling-gate-sha256',required=True);args=parser.parse_args()
    v7_checked_frame(args.root_scheduling_gate,args.root_scheduling_gate_sha256)
    snapshot_module,linux_job=load_helpers()
    global strict_json_loads,same_json
    strict_json_loads,same_json=snapshot_module.strict_json_loads,snapshot_module.same_json
    fresh((BUILD,LOG,OUT));OUT.mkdir()
    save('launch-start.json',{'schema':'persistent_string_promotion_recovery_outer_start_v7','recorded_utc':utc(),
         'launcher_pid':os.getpid(),'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,
         'proof_acceptance':False,'full_port_complete':False})
    started=utc();plan=None;child_exit=None
    try:
        plan,env,record=preflight_v7(snapshot_module.Snapshot(),linux_job,args.root_scheduling_gate,args.root_scheduling_gate_sha256)
        save('preflight.json',record);fresh((BUILD,LOG))
        with LOG.open('x') as stream:
            child_exit=subprocess.call(plan['command_argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env);stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit');outer_exit=child_exit;status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'persistent_string_promotion_recovery_outer_failure_v7','recorded_utc':utc(),
             'exception':traceback.format_exc(),'failed_group_scan':getattr(error,'scan_report',None),
             'producer_exit_code':child_exit,'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'persistent_string_promotion_recovery_outer_outcome_v7','started_utc':started,'finished_utc':utc(),
        'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),
        'command_argv':None if plan is None else plan['command_argv'],
        'expected_request_sha256':None if plan is None else plan['expected_request_sha256'],
        'root_gate_path':str(args.root_scheduling_gate),'root_gate_sha256':args.root_scheduling_gate_sha256,
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal);print(json.dumps(terminal,allow_nan=False),flush=True);raise SystemExit(outer_exit)
