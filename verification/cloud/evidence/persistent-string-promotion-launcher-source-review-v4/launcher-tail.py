
def predecessors(snapshot, plan):
    native = plan['predecessors']['native']; promotion = plan['predecessors']['promotion694']
    prefix = plan['predecessors']['prefix1713']
    nc,no,nr = failed_native(snapshot,native)
    pc,po,pr,leaders = failed_promotion(snapshot,promotion)
    fc,fo,fr = failed_prefix(snapshot,prefix)
    require(timestamp(no['finished_utc'])<=timestamp(po['started_utc']) and timestamp(po['finished_utc'])<=timestamp(fo['started_utc']),'wrong predecessor serial chronology')
    inputs={}
    for path,digest in native['command_inputs_sha256'].items():
        snapshot.file(path,digest); _,canonical=snapshot.bind(path); inputs[str(canonical)]=digest
    require(same_json(nr['inputs'],inputs) and same_json(nr['policy'],native['runner_policy']),'native planned command/resource identity differs')
    return {'native':{'collection':nc,'outcome':no,'leaders':[nr['leader']],'status':'failed_on_upstream_admitted_declarations','proof_acceptance':False},
            'promotion694':{'collection':pc,'outcome':po,'leaders':leaders,'status':'failed_before_kernel','proof_acceptance':False},
            'prefix1713':{'collection':fc,'outcome':fo,'leaders':[fr['leader']],'status':'preparation_failed_before_build_or_kernel','proof_acceptance':False}}


def verify_recipe(snapshot, plan):
    recipe = snapshot.json(plan['recipe']['path'],plan['recipe']['sha256'])
    peer = snapshot.json(plan['independent_recipe_review']['path'],plan['independent_recipe_review']['sha256'])
    review = snapshot.json(plan['root_recipe_review']['path'],plan['root_recipe_review']['sha256'])
    require(recipe['schema']=='persistent_string_promotion_partial583_launch_candidate_v2','wrong repaired recipe schema')
    require(review['schema']=='persistent_string_promotion_launch_root_source_review_v2' and review['source_review_passed'] is True and review['separate_outer_launcher_review_required'] is True,'wrong root source disposition')
    require(peer['source_review_pass'] is True and peer['candidate_sha256']==plan['recipe']['sha256'],'wrong independent source disposition')
    for record in (recipe,peer,review):
        require(record['execution_authorization'] is False and record['actual_job_started'] is False and record['proof_acceptance'] is False and record['full_port_complete'] is False,'source review claims execution/acceptance')
    integer(review['checked_input_count'],'root checked source/control count',expected=1522)
    require(len(review['checked_files'])==1522,'incomplete root source/control map')
    for path,digest in review['checked_files'].items():
        p=Path(path); snapshot.file(p if p.is_absolute() else ROOT/p,digest)
    request = recipe['outer_request_expected']
    require(same_json(recipe['command_argv'],plan['command_argv']) and recipe['cwd']==str(ROOT),'new694command differs')
    require(request['build']==str(BUILD) and recipe['driver_sha256']==plan['driver_sha256'],'wrong repaired build/driver')
    encoded=(json.dumps(request,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    digest=hashlib.sha256(encoded).hexdigest()
    require(digest==recipe['outer_request_expected_sha256']==review['expected_request_sha256']==peer['expected_request_sha256']==plan['expected_request_sha256'],'wrong exact repaired request bytes')
    require(same_json(request['resource_contract'],plan['resource_contract']) and same_json(recipe['resource_contract'],plan['resource_contract']),'changed resource contract')
    require(request['partial_result_sha256']==recipe['partial_certificate_sha256']==plan['partial_certificate_sha256'],'wrong original583 origin')
    snapshot.file(request['partial_result'],plan['partial_certificate_sha256'])
    snapshot.file(recipe['command_argv'][1],plan['driver_sha256'])
    snapshot.file(request['plan'],recipe['plan_sha256'])
    snapshot.file(request['source_pins'],recipe['source_pins_sha256'])
    for record in (recipe,review,peer):
        integer(record['source_modules'] if 'source_modules' in record else record['module_count'],'recipe source count',expected=694)
    require(recipe['expected_reuse']==review['expected_reuse']==peer['expected_reuse']==577 and recipe['expected_compile']==review['expected_fresh_compiles']==peer['expected_fresh_compiles']==117,'wrong planned reuse partition')
    return recipe


def preflight(snapshot, linux_job):
    plan = snapshot.json(PLAN,PLAN_SHA)
    for path,digest in plan['source_pins'].items(): snapshot.file(path,digest)
    snapshot.file(__file__)
    recipe = verify_recipe(snapshot,plan)
    python = recipe['python']; env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    require(recipe['command_argv'][0]=='python3' and shutil.which('python3',path=env.get('PATH'))==python['which_path'],'python3 lookup differs')
    require(str(Path(sys.executable).resolve(strict=True))==python['resolved_path'] and str(Path(python['which_path']).resolve(strict=True))==python['resolved_path'],'selected Python identity differs')
    snapshot.file(python['resolved_path'],python['sha256'])
    require(not any(env.get(key) for key in ('COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM')),'unsupported proof runtime override')
    require(linux_job.DEFAULT_LOCK==Path('/workspace/.proof-linux/proof.lock'),'changed shared proof lock')
    previous=predecessors(snapshot,plan)
    memory=linux_job.memory_sample()
    require(type(memory['effective_headroom_bytes']) is int and memory['effective_headroom_bytes']>=11*1024**3,'actual headroom below11GiB')
    disks={str(root):shutil.disk_usage(root).free for root in (ROOT,BUILD.parent)}
    require(all(type(value) is int and value>=4*1024**3 for value in disks.values()),'actual free disk below4GiB')
    fresh((BUILD,LOG))
    for parent in (BUILD.parent,LOG.parent,OUT.parent): snapshot.bind(parent)
    bindings=snapshot.finish()
    # Last external observation: no stale scan is reused after provenance work.
    scan=scan_groups([leader for row in previous.values() for leader in row['leaders']])
    return plan,env,{'schema':'persistent_string_promotion_actual_launch_preflight_v2','recorded_utc':utc(),
        'checked_inputs':snapshot.files,'terminal_observations':bindings,'predecessors':previous,'prior_group_scan':scan,
        'source_modules':694,'expected_reuse':577,'expected_fresh':117,'memory':memory,'minimum_headroom_bytes':11*1024**3,
        'disk_free_bytes':disks,'minimum_disk_bytes':4*1024**3,'command_argv':plan['command_argv'],
        'expected_request_sha256':plan['expected_request_sha256'],'original_live_origin_chain_delegated_to_frozen_producer':True,
        'proof_acceptance':False,'full_port_complete':False,'scope':'Scheduling only after three exact failures; no failure acceptance or chaining.'}


def main():
    optimization_guard()
    snapshot_module,linux_job=load_helpers()
    global strict_json_loads,same_json
    strict_json_loads,same_json=snapshot_module.strict_json_loads,snapshot_module.same_json
    fresh((BUILD,LOG,OUT)); OUT.mkdir()
    save('launch-start.json',{'schema':'persistent_string_promotion_outer_start_v2','recorded_utc':utc(),'launcher_pid':os.getpid(),'proof_acceptance':False,'full_port_complete':False})
    started=utc(); plan=None; child_exit=None
    try:
        plan,env,record=preflight(snapshot_module.Snapshot(),linux_job)
        save('preflight.json',record); fresh((BUILD,LOG))
        with LOG.open('x') as stream:
            child_exit=subprocess.call(plan['command_argv'],cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT,env=env)
            stream.flush();os.fsync(stream.fileno())
        integer(child_exit,'producer exit'); outer_exit=child_exit
        status='producer_exited_zero_not_proof_accepted' if child_exit==0 else 'producer_failed'
    except BaseException as error:
        status='launcher_refused_or_failed';outer_exit=1
        save('launch-failure.json',{'schema':'persistent_string_promotion_outer_failure_v2','recorded_utc':utc(),'exception':traceback.format_exc(),'failed_group_scan':getattr(error,'scan_report',None),'producer_exit_code':child_exit,'proof_acceptance':False,'full_port_complete':False})
    terminal={'schema':'persistent_string_promotion_actual_outer_outcome_v2','started_utc':started,'finished_utc':utc(),
        'status':status,'outer_exit_code':outer_exit,'producer_exit_code':child_exit,'outer_log':str(LOG),
        'command_argv':None if plan is None else plan['command_argv'],
        'expected_request_sha256':None if plan is None else plan['expected_request_sha256'],
        'proof_acceptance':False,'full_port_complete':False}
    save('outer-outcome.json',terminal); print(json.dumps(terminal,allow_nan=False),flush=True)
    raise SystemExit(outer_exit)


if __name__=='__main__': main()
