def v12_history_require_activation():
    v11_history_require_activation()
    need(V12_HELPER_STATUS=='SOURCE_CANDIDATE' and set(V12_HISTORY_STATIC_BINDINGS)=={
        'canonical_promotion','v6_root_preservation_disposition','v6_independent_preservation_review',
        'v6_manifest','v6_collection','v6_root_actual','v6_root_source','v6_source_peer',
        'prefix_history','prefix_vectors','prefix_status'},'closed V12 source binding interface')
    for value in V12_HISTORY_STATIC_BINDINGS.values():ref(value)


def v12_history_scope(inputs,history,context):
    prefix=inputs.doc(V12_PREFIX_HISTORY);vectors=inputs.doc(V12_PREFIX_VECTORS);status=inputs.doc(V12_PREFIX_STATUS)
    prior=inputs.doc(V12_PRIOR_SEVEN_HISTORY)
    need(prefix['schema']=='persistent_string_promotion_completed_prefix_with_direct_linux_job_v1' and
         prefix['issuer']=='source_candidate' and prefix['all_jobs_since_disposition_listed']is False,
         'frozen source prefix never becomes root runtime authority')
    need(same(status['history'],V12_PREFIX_HISTORY)and same(status['vectors'],V12_PREFIX_VECTORS)and
         status['source_only']is True and status['complete_for_future_admission']is False and
         status['root_history_issued']is False and status['included_completed_job_count']==11,
         'mandatory incomplete source-prefix status retained')
    flags(prefix);flags(vectors);flags(status)
    need(same(vectors['history'],V12_PREFIX_HISTORY)and len(vectors['leaders'])==585 and
         len(vectors['required_absent_pids'])==59 and
         same(vectors['counts'],{'full_leaders':585,'full_controls':59,'listed_job_receipts':351,
                                'earlier_baseline_leaders_outside_listed_jobs':234}),
         'closed eleven-job vector and baseline accounting')
    need(type(history['jobs'])is list and len(history['jobs'])==11 and same(history['jobs'],prefix['jobs'])and
         same(history['jobs'][:7],prior['jobs'])and same(history['root_disposition'],prior['root_disposition']),
         'exact prior seven plus70628/20696/42707/46293 jobs only')
    need([j['session_id']for j in history['jobs']]==[72360,87689,35992,None,46479,73700,64642,70628,20696,42707,46293] and
         sum(len(j['receipt_refs'])for j in history['jobs'])==351 and len(history['jobs'][3]['receipt_refs'])==1,
         'genuine null-session collection and complete351 listed receipts')
    need(len(context['leaders'])==234 and same(context['leaders'],vectors['leaders'][:234]),
         'authenticated234 earlier baseline leaders retained')
    need(same(history['all_known_control_pids'],vectors['required_absent_pids']),
         'exact59 recorded controls without fresh-absence inference')


def v12_direct_collection_validator(source,sid):
    need(type(sid)is int and sid in (42707,46293),'only two exact direct diagnostic adapters')
    need(type(source)is bytes and hashlib.sha256(source).hexdigest()==FIXED['post'][1],'pinned pure full11 validator')
    spec=V12_DIRECT_SPECS[sid];parsed=ast.parse(source)
    names={'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'}
    selected=[copy.deepcopy(n)for n in parsed.body if isinstance(n,ast.FunctionDef)and n.name in names]
    need(len(selected)==len(names)and {n.name for n in selected}==names,'exact direct pure validator functions')
    fn=next(n for n in selected if n.name=='validate_collection')
    targets={
      ast.dump(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'",mode='eval').body,include_attributes=False):('schema','expected_schema'),
      ast.dump(ast.parse("result['exit_code'] == 0",mode='eval').body,include_attributes=False):('exit','expected_exit')}
    stdout=ast.dump(ast.parse('canon(outcome)',mode='eval').body,include_attributes=False)
    counts={'schema':0,'exit':0,'stdout':0}
    class Adapt(ast.NodeTransformer):
        def visit_Compare(self,node):
            entry=targets.get(ast.dump(node,include_attributes=False))
            if entry:
                kind,name=entry;counts[kind]+=1
                expression=("collection['schema'] == "if kind=='schema'else"result['exit_code'] == ")+name
                return ast.copy_location(ast.parse(expression,mode='eval').body,node)
            return self.generic_visit(node)
        def visit_Call(self,node):
            if ast.dump(node,include_attributes=False)==stdout:
                counts['stdout']+=1
                return ast.copy_location(ast.parse('direct_stdout(outcome)',mode='eval').body,node)
            return self.generic_visit(node)
    fn=Adapt().visit(fn);need(counts=={'schema':1,'exit':1,'stdout':1},'exact three direct validator predicates')
    selected=[fn if n.name=='validate_collection'else n for n in selected]
    scope={'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,'ROOT':ROOT,
           'expected_schema':spec['job']['collection_schema'],'expected_exit':spec['job']['exit_code'],
           'direct_stdout':lambda value:json.dumps(value,allow_nan=False)}
    exec(compile(ast.fix_missing_locations(ast.Module(body=selected,type_ignores=[])),
                 '<exact-direct-linux-job-full11-schema-exit-stdout-only>','exec',dont_inherit=True,optimize=0),scope)
    return scope['validate_collection']


def v12_direct_diagnostic(inputs,job,legacy,history):
    exact(job,'role session_id actual_command_count all_command_receipts_listed collection collection_schema receipt_refs control_pids exit_code raw_command_exit_code runner_status terminal_protocol','exact direct diagnostic row')
    sid=job['session_id'];need(type(sid)is int and sid in (42707,46293),'only exact retained direct diagnostics')
    spec=V12_DIRECT_SPECS[sid];need(same(job,spec['job']),'all twelve direct fields equal exact recorded job')
    collection=inputs.doc(spec['collection']);receipt=inputs.doc(spec['receipt']);request=inputs.doc(spec['request'])
    observation=inputs.doc(spec['ancestry']);manifest=inputs.doc(spec['copy_manifest']);root=inputs.doc(spec['source_root'])
    proposal=inputs.doc(spec['proposal']);inputs.raw(spec['runner_source'])
    need(proposal['existing_runner']==spec['runner_source']and receipt['runner_sha256']==legacy['RUNNER_SHA']==spec['runner_source']['sha256'],
         'direct diagnostic exact frozen linux_job identity')
    need(receipt['schema']==1 and receipt['scope']=='command execution evidence only' and
         type(receipt['exit_code'])is int and receipt['exit_code']==job['raw_command_exit_code']and
         receipt['status']==job['runner_status']and receipt['elapsed_seconds']==spec['elapsed'],
         'exact direct runner receipt/status/raw terminal')
    need(root['issuer']=='root'and root['source_review_passed']is True and receipt['cwd']==spec['cwd'],
         'direct reviewed source and exact isolated destination')
    need(request['copy_manifest']['sha256']==spec['copy_manifest']['sha256']and
         receipt['inputs']=={**manifest['input_sha256'],request['copy_manifest']['path']:request['copy_manifest']['sha256']}and
         len(receipt['inputs'])==588 and len(manifest['input_sha256'])==587,'complete exact588 direct input declarations')
    policy={'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
            'reserve_bytes':7*2**30,'rss_cap_bytes':4*2**30,'sampling_seconds':0.1,'timeout_seconds':300.0,
            'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    need(same(receipt['policy'],policy)and root['timeout_seconds']==300 and root['rss_cap_bytes']==4*2**30 and
         root['reserve_bytes']==7*2**30 and root['shared_lock']=='/workspace/.proof-linux/proof.lock',
         'unchanged exact direct300s4GiB7GiB shared lock policy')
    if sid==42707:
        copy_root=inputs.doc(spec['copy_root']);parameters=inputs.doc(spec['copy_parameters'])
        need(root['copy_preparation_authorized_after_concrete_preservation_acceptance']is True and
             root['diagnostic_launch_authorized_after_verified_copy_handoff']is True and
             same(root['compiler_argv'],proposal['compiler_argv']),'exact reviewed failed diagnostic source interface')
        inputs.raw(root['copy_helper'])
        need(copy_root['issuer']=='root'and copy_root['diagnostic_launch_authorized']is True and copy_root['copy_terminal_exit_code']==0 and
             copy_root['copied_input_hashes_and_recorded_identities_rechecked']is True and copy_root['runner_inputs']==588 and
             same(copy_root['copy_manifest'],request['copy_manifest'])and
             copy_root['checked_files'].get(spec['source_root']['path'])==spec['source_root']['sha256']and
             copy_root['checked_files'].get(spec['proposal']['path'])==spec['proposal']['sha256'],
             'failed diagnostic exact root copy verification and dispatch source')
        need(same(manifest['parameters'],spec['copy_parameters'])and same(manifest['reviewed_proposal'],spec['proposal'])and
             same(manifest['accepted_preservation'],{k:v for k,v in parameters.items()if k in manifest['accepted_preservation']}),
             'failed diagnostic copy provenance')
        need(receipt['failure']=='RuntimeError: wall time cap'and receipt['exit_code']==-15,
             'only exact42707 stopped diagnostic receives raw negative terminal')
        need(observation['actual_tool_session']==42707 and observation['request_sha256']==receipt['evidence_files']['request.json'],
             'failed direct ancestry binds exact raw request')
        argv=['env',*[k+'='+v for k,v in sorted(proposal['runtime_environment'].items())],*proposal['runner_argv_after_preservation_and_verified_copy']]
        flags(copy_root);v10_historical_checked_map(inputs,copy_root['checked_files'],legacy,history)
    else:
        old=inputs.doc(spec['previous_copy_manifest']);peer=inputs.doc(root['peer'])
        need(same(request['root_review'],spec['source_root'])and root['copy_verified']is True and root['diagnostic_launch_authorized']is True and
             root['runner_inputs']==588 and same(root['copy_manifest'],request['copy_manifest']),
             'passed isolated diagnostic exact root source and copy clearance')
        need(root['candidate_sha256']==manifest['candidate']['sha256']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617'and
             same(manifest['independent_source_review'],root['peer'])and root['both_statements_imports_models_and_second_proof_unchanged']is True and
             root['no_admissions_or_kernel_bypass']is True and manifest['canonical_source_modified']is False and
             manifest['old_timing_context_modified']is False and manifest['usable_as_origin']is False,
             'isolated candidate proof interface and historical copy integrity')
        old_cwd=proposal['diagnostic_copy_cwd'];new_cwd=spec['cwd']
        need(all(p.startswith(old_cwd+'/')for p in old['input_sha256'])and
             all(p.startswith(new_cwd+'/')for p in manifest['input_sha256']),'exact two copied-input roots')
        old_relative={p[len(old_cwd)+1:]:h for p,h in old['input_sha256'].items()}
        new_relative={p[len(new_cwd)+1:]:h for p,h in manifest['input_sha256'].items()}
        need(old_relative.keys()==new_relative.keys()and
             [p for p in old_relative if old_relative[p]!=new_relative[p]]==['AguaLArenaPoolCopy0.v']and
             new_relative['AguaLArenaPoolCopy0.v']==root['candidate_sha256'],
             'only809b Pool source differs among587 copied input declarations')
        old_evidence=proposal['diagnostic_evidence_root'];new_evidence=spec['attempt'].rsplit('/',1)[0]
        def route(token):
            if token==old_cwd or token.startswith(old_cwd+'/'):return new_cwd+token[len(old_cwd):]
            if token==old_evidence or token.startswith(old_evidence+'/'):return new_evidence+token[len(old_evidence):]
            return token
        argv=['env',*[k+'='+v for k,v in sorted(proposal['runtime_environment'].items())],*[route(t)for t in proposal['runner_argv_after_preservation_and_verified_copy']]]
        need(receipt['failure']is None and receipt['exit_code']==0,'exact successful isolated compiler terminal')
        need(observation['attempt']==spec['attempt']and observation['unobserved_pids']==[],
             'passed diagnostic observed complete attempt ancestry')
        actual=inputs.doc(spec['root_actual']);actual_peer=inputs.doc(spec['peer_actual'])
        need(actual['schema']=='pool_copy0_v6_qed_factor_root_actual_review_v1'and actual['issuer']=='root'and
             actual['actual_tool_session']==46293 and actual['actual_terminal_exit_code']==0 and
             actual['full_actual_start_polls_terminal_verified']is True and actual['diagnostic_only']is True and
             actual['recursive_kernel_audit_performed']is False and actual['whole694_endpoint_accepted']is False and
             actual['usable_as_origin']is False,'root accepts isolated direct execution only')
        need(actual_peer['schema']=='pool_copy0_v6_qed_factor_independent_actual_review_v1'and
             actual_peer['diagnostic_review_passed']is True and same(actual_peer['blocking_findings'],[])and
             actual_peer['start_local_recorded_utc_present']is False,
             'independent direct review preserves unavailable start clock')
        for value in (peer,actual,actual_peer):
            flags(value)
            v10_historical_checked_map(inputs,value['checked_files'],legacy,history)
    for value in (request,root,manifest,receipt,observation):flags(value)
    v10_historical_checked_map(inputs,root['checked_files'],legacy,history)
    v10_historical_checked_map(inputs,receipt['inputs'],legacy,history)
    need(request['tool']=='exec_command'and same(request['arguments'],collection['start']['arguments'])and
         request['arguments']['cmd']==shlex.join(argv)and request['arguments']['workdir']==ROOT and
         shlex.split(request['arguments']['cmd'])==argv and
         same(request['compiler_argv'],receipt['command'])and same(receipt['command'],proposal['compiler_argv'])and
         same(argv[argv.index('--')+1:],receipt['command']),'direct exact reviewed CLI and compiler argv')
    envelope={'attempt':spec['attempt'],'status':receipt['status'],'failure':receipt['failure']}
    v12_direct_collection_validator(inputs.raw(fixed('post')),sid)(collection,argv,envelope)
    need(type(collection['session_id'])is int and collection['session_id']==sid and
         [call['tool_result']['chunk_id']for call in [collection['start'],*collection['collections']]]==spec['chunks'],
         'all exact direct start/poll/terminal returns preserved')
    chain=observation['recorded_worker_ancestry']
    need([row['pid']for row in chain]==spec['chain']and [row['ppid']for row in chain]==spec['chain'][1:]+[0],
         'complete exact direct worker-to-service raw chain')
    for row in chain:need(same(legacy['parse_proc_stat'](row['raw_stat'],row['pid']),row),'direct raw stat reparsed without fabrication')
    need(all(same(receipt['leader'][k],chain[0][k])for k in ('pid','ppid','pgrp','start_ticks'))and
         receipt['leader']['pid']==receipt['leader']['pgrp']==spec['chain'][0]and
         receipt['leader']['ppid']==spec['chain'][1],'direct receipt leader and observed parent chain')
    legacy['validate_leader'](receipt['leader'])
    controls=sorted(row['pid']for row in chain[1:-1])
    need(same(controls,spec['controls'])and same(job['control_pids'],controls)and
         observation['complete_chain_observed_at_this_time']is True and observation['current_absence_observed']is False,
         'exact four task controls exclude only recorded persistent service')
    began,ended,collected=utc(receipt['started_utc']),utc(receipt['finished_utc']),utc(collection['recorded_utc'])
    need(began<=utc(observation['recorded_utc'])<=ended<=collected,'available enclosing direct chronology only')
    return {'leader':receipt['leader'],'controls':controls,'began':began,'ended':ended,'collected':collected}
