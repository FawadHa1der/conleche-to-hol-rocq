"""Closed historical generation5 preservation route; source-only fragment.

This fragment performs no process scan, archive creation or proof execution.
Its caller supplies the complete finite physical input map and V11 provenance.
The exact64642 collection lacks local poll timestamps; no timestamps are added.
"""
V11_G5_COLLECTION_SCHEMA = 'promotion_generation5_preservation_actual_tool_terminal_collection_v1'
V11_G5_OUTCOME_SCHEMA = 'promotion_generation5_preservation_outer_outcome_v1'
V11_G5_SOURCE = E+'/persistent-string-promotion-generation5-preservation-source-v1'
V11_G5_OUTER = E+'/persistent-string-promotion-generation5-preservation-actual-v1'
V11_G5_EVIDENCE_ROOT = '/workspace/.proof-native/persistent-string-promotion-generation5-preservation-jobs-v1'
V11_G5_ATTEMPT = V11_G5_EVIDENCE_ROOT+'/20261211T011402-253e8f5a5d06410a97ae7e9c28e0dac9'
V11_G5_ANCHORS = {
 'template': {'path':E+'/persistent-string-promotion-generation5-preservation-root-source-v1/command-template.json','sha256':'543c9a437030a82c007e54e06e988daabde2d621a59e7d9ebd0507cf6a09e8c8'},
 'launcher': {'path':E+'/persistent-string-promotion-generation5-preservation-root-source-v1/launch.py','sha256':'aca32de3871608c89ec2b37d5e4040ac984abd77962f9cf27d98d315de99aacf'},
 'root_source': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-root-source-review-v1.json','sha256':'49302f723a68e89f03e2b109e1a2deafab8894fd9dbed9a5437adac1632fb5c5'},
 'source_peer': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-independent-source-review-v1.json','sha256':'d532badfee131b3280bd8dbdd79f2932f439c3c0ac375bb3b35bac9761e0b5ee'},
 'recipe': {'path':V11_G5_SOURCE+'/launch-recipe.json','sha256':'1b66732ff31c54b89db0771fa6dd4aea6ba9d9ea76633c77e2579aa5cc0769ee'},
 'worker': {'path':V11_G5_SOURCE+'/worker.py','sha256':'19e8e4ae57b7e973a2f38f4409fcae19938413f793669d0a50cb1d0a79df736a'},
 'loader': {'path':V11_G5_SOURCE+'/exact-source-dispatch-guard.py.txt','sha256':'3a849524ca01835662229b06f66dd545f70bba0bdf99bf752fcf912083aad694'},
 'collection': {'path':V11_G5_OUTER+'/tool-terminal-collection.json','sha256':'b45a387a945edda08a5d3cff40dc075cb46be2dcd35d8c97eb844fa9080d7d1c'},
 'outcome': {'path':V11_G5_OUTER+'/outer-outcome.json','sha256':'51b616b36de6f1ad9acdd3801208492eb8cf672474412204589f0001eb6f7ddf'},
 'launch_start': {'path':V11_G5_OUTER+'/launch-start.json','sha256':'dbf86de3c7bb9188f85f9c6dbedaf66d52f8cfc1c6d4cae5726de0f8370d4e4b'},
 'preflight': {'path':V11_G5_OUTER+'/preflight.json','sha256':'6488b9b37027251df5d86a1c8cf6844901f07d9c768994e21f187bfca8f6a729'},
 'receipt': {'path':V11_G5_ATTEMPT+'/receipt.json','sha256':'adfb505da98b033b9682793935c39529cce900745ca8e2061a88c5d796314455'},
 'manifest': {'path':E+'/persistent-string-promotion-failure-v5/archive-manifest.json','sha256':'33df4970b386f0236ebac7612611694a805dfe5dbc03b9e0c887e5b3bdc2b2f9'},
 'archive': {'path':E+'/persistent-string-promotion-failure-v5/whole-failed-generation.tar.gz','sha256':'6080e94cbed49f297ad236c1c3b8fe49aa0fcde57b237719e545982d04d9059c'},
 'root_actual': {'path':CLOUD+'/persistent-string-promotion-generation5-preservation-root-actual-review-v1.json','sha256':'18a9ef78f4c95c2309fe497183f7ad9913741c2ed3fa8c9ffe244917e9dc2996'},
 'timestamp_refusal': {'path':V11_G5_OUTER+'/confirm-attempt01-tool-return.json','sha256':'d11ca601069a0aded361dcf901be0569e743129d99874abcd54615426218e2c6'},
 'root_confirmation_source': {'path':V11_G5_OUTER+'/confirm-v2.py','sha256':'3e774e9f0ff03328cb37e0002292ea3b8f7f57bff968b44f1e6e32aba5937254'},
}


def v11_generation5_job(job):
    # Route every claim of this schema here, so a changed session cannot fall
    # through to a generic route. The exact64642 restriction is below.
    return job['collection_schema'] == V11_G5_COLLECTION_SCHEMA


def v11_generation5_collection_validator(source):
    """Pinned full11 validator with exact64642 untimed-wrapper specialization.

    Schema and stdout encoder differ. The exact four-statement poll timestamp
    block becomes its three-field wrapper predicate. Raw result shape, argv,
    session, ordered returns, top-last equality and successful terminal remain.
    """
    need(type(source) is bytes and hashlib.sha256(source).hexdigest() == FIXED['post'][1],
         'generation5 pinned pure collection validator')
    parsed = ast.parse(source)
    names = {'require','canon','same','strict_json','integer','utc','no_acceptance','validate_collection'}
    nodes = [copy.deepcopy(n) for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name in names]
    need(len(nodes) == len(names) and {n.name for n in nodes} == names, 'generation5 exact pure function selection')
    function = next(n for n in nodes if n.name == 'validate_collection')
    shape = lambda n: ast.dump(n,include_attributes=False)
    schema_expr = shape(ast.parse("collection['schema'] == 'hol_remaining100_completed_audit_actual_tool_terminal_collection_v1'",mode='eval').body)
    stdout_expr = shape(ast.parse('canon(outcome)',mode='eval').body)
    old_poll = ast.parse("""require(set(call) == {'tool', 'arguments', 'tool_result', 'recorded_utc'}, 'poll fields')
instant = utc(call['recorded_utc'])
require(previous is None or previous <= instant, 'poll chronology')
previous = instant""").body
    new_poll = ast.parse("require(set(call) == {'tool', 'arguments', 'tool_result'}, 'exact untimed64642 poll fields')").body
    counts = {'schema':0,'stdout':0,'poll':0}
    class Adapt(ast.NodeTransformer):
        def visit_Compare(self,node):
            if shape(node) == schema_expr:
                counts['schema'] += 1
                return ast.copy_location(ast.parse('collection[\'schema\'] == expected_collection_schema',mode='eval').body,node)
            return self.generic_visit(node)
        def visit_Call(self,node):
            if shape(node) == stdout_expr:
                counts['stdout'] += 1
                return ast.copy_location(ast.parse('sorted_default_json(outcome)',mode='eval').body,node)
            return self.generic_visit(node)
        def visit_If(self,node):
            if isinstance(node.test,ast.Name) and node.test.id == 'index' and len(node.body)>=4 and all(shape(a)==shape(b)for a,b in zip(node.body[:4],old_poll)):
                counts['poll'] += 1
                node.body = copy.deepcopy(new_poll)+node.body[4:]
            return self.generic_visit(node)
    function=Adapt().visit(function)
    need(counts=={'schema':1,'stdout':1,'poll':1},'generation5 exact schema/stdout/untimed-wrapper delta')
    nodes=[function if n.name=='validate_collection' else n for n in nodes]
    module=ast.fix_missing_locations(ast.Module(body=nodes,type_ignores=[]))
    namespace={'datetime':datetime,'hashlib':hashlib,'json':json,'math':math,'re':re,'shlex':shlex,
               'ROOT':ROOT,'expected_collection_schema':V11_G5_COLLECTION_SCHEMA,
               'sorted_default_json':lambda value:json.dumps(value,sort_keys=True)}
    exec(compile(module,'<exact64642 untimed full11 specialization>','exec',dont_inherit=True,optimize=0),namespace)
    def validate(collection,argv,outcome):
        need(type(collection['session_id'])is int and collection['session_id']==64642,'only observed generation5 session64642')
        calls=[collection['start'],*collection['collections']]
        need([x['tool_result']['chunk_id']for x in calls]==['6f4053','6456f6','4282c6'],'all and only three observed generation5 returns')
        need(utc(outcome['started_utc'])<=utc(outcome['finished_utc'])<=utc(collection['recorded_utc']),
             'generation5 enclosing chronology; per-poll UTC is unavailable')
        return namespace['validate_collection'](collection,argv,outcome)
    return validate


def v11_generation5_template_argv(inputs,legacy,history):
    template=inputs.doc(V11_G5_ANCHORS['template'])
    exact(template,'schema actual_dispatch_performed_by_template actual_tool_collection_schema argv cwd full_port_complete outer_outcome_schema proof_acceptance stdout_encoding','generation5 exact reviewed command template')
    need(template['schema']=='promotion_generation5_preservation_root_command_template_v1' and
         template['actual_dispatch_performed_by_template']is False and template['cwd']==ROOT,'generation5 inert template')
    flags(template)
    need(template['actual_tool_collection_schema']==V11_G5_COLLECTION_SCHEMA and template['outer_outcome_schema']==V11_G5_OUTCOME_SCHEMA and
         template['stdout_encoding']=="json.dumps(outcome,sort_keys=True)+'\\n' with default separators",'generation5 closed schema/stdout')
    argv=template['argv']
    need(type(argv)is list and len(argv)==9 and all(type(x)is str for x in argv[:-1]) and argv[-1]is None,'generation5 exact deferred nine-token argv')
    loader=inputs.raw(V11_G5_ANCHORS['loader']).decode('utf-8')
    expected=[PYTHON,'-I','-B','-c',loader,V11_G5_ANCHORS['launcher']['path'],V11_G5_ANCHORS['launcher']['sha256'],V11_G5_ANCHORS['root_source']['path'],None]
    need(same(argv,expected),'generation5 sole reviewed loader/launcher/root selection')
    argv=list(argv);argv[-1]=V11_G5_ANCHORS['root_source']['sha256']
    review=inputs.doc(V11_G5_ANCHORS['root_source']);peer=inputs.doc(V11_G5_ANCHORS['source_peer'])
    need(review['schema']=='persistent_string_promotion_generation5_preservation_root_source_review_v1' and
         review['issuer']=='root' and review['source_review_passed']is True and
         review['actual_preservation_authorized_after_fresh_serial_admission']is True and
         same(review['independent_review'],V11_G5_ANCHORS['source_peer']),'generation5 root source clearance')
    flags(review,('compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(peer['schema']=='persistent_string_promotion_generation5_preservation_independent_source_review_v1' and
         peer['source_review_passed']is True and same(peer['blocking_findings'],[]) and
         same(peer['root_launcher'],V11_G5_ANCHORS['launcher']) and same(peer['root_launcher_command_template'],V11_G5_ANCHORS['template']),
         'generation5 independent exact launcher/template source review')
    flags(peer,('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    need(same(review['launcher'],V11_G5_ANCHORS['launcher']) and same(review['worker'],V11_G5_ANCHORS['worker']) and
         same(peer['worker'],V11_G5_ANCHORS['worker']) and same(peer['recipe'],V11_G5_ANCHORS['recipe']),
         'generation5 reviewed worker/recipe bindings')
    for record in (review,peer):
        for name in ('launcher','template','recipe','worker'):
            value=V11_G5_ANCHORS[name]
            need(record['checked_files'].get(value['path'])==value['sha256'],'generation5 source map omitted '+name)
        v10_historical_checked_map(inputs,record['checked_files'],legacy,history)
    return argv


def v11_generation5_controls(job,preflight,receipt,root,legacy):
    """Retain every actually observed archive control, including ancestors."""
    need(same(job['control_pids'],[109912,109914,109915,109916]),'generation5 exact four observed controls')
    chain=preflight['launcher_observed_ancestry']
    need(type(chain)is list and len(chain)==5,'generation5 complete raw launcher ancestry')
    identities=[(109916,109915,109915,4104592,'R'),(109915,109915,109914,4104592,'S'),
                (109914,109914,109912,4104592,'S'),(109912,109912,599,4104590,'S'),(599,599,0,1908,'S')]
    for row,expected in zip(chain,identities):
        exact(row,'pid pgrp ppid start_ticks state raw_stat','generation5 raw ancestry row')
        need(all(type(row[key])is int and row[key]==value for key,value in zip(('pid','pgrp','ppid','start_ticks'),expected[:4])) and
             row['state']==expected[4],'generation5 exact ancestry identity')
        parsed=legacy['parse_proc_stat'](row['raw_stat'],row['pid'])
        need(all(same(parsed[key],row[key])for key in ('pid','pgrp','ppid','start_ticks','state')),
             'generation5 retained raw stat and structured identity agree')
    need(same(root['new_control_rows'],chain[:-1]),'generation5 root control rows match ancestry excluding only shared599')
    leader={'pid':109919,'pgrp':109919,'ppid':109916,'start_ticks':4104705,'rss_bytes':0,'state':'R'}
    need(same(receipt['leader'],leader) and same(root['new_worker_leader'],leader),'generation5 exact worker leader and launcher parent')


def v11_generation5_preservation_receipt(inputs,job,outcome,argv,legacy,history):
    recipe=inputs.doc(V11_G5_ANCHORS['recipe'])
    need(recipe['schema']=='persistent_string_promotion_generation5_preservation_source_recipe_v1' and recipe['cwd']==ROOT and
         same(recipe['python'],{'path':PYTHON,'sha256':PYTHON_SHA}) and same(recipe['worker'],V11_G5_ANCHORS['worker']) and
         same(recipe['loader'],V11_G5_ANCHORS['loader']),'generation5 closed recipe identity')
    flags(recipe,('execution_authorization','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    loader=inputs.raw(recipe['loader']).decode('utf-8')
    worker_argv=[PYTHON,'-I','-B','-c',loader,recipe['worker']['path'],recipe['worker']['sha256']]
    need(same(recipe['worker_command_argv'],worker_argv) and same(outcome['command_argv'],worker_argv),'generation5 exact worker argv')
    need(type(job['actual_command_count'])is int and job['actual_command_count']==1 and job['all_command_receipts_listed']is True and
         same(job['receipt_refs'],[V11_G5_ANCHORS['receipt']]),'generation5 exactly one observed preservation receipt')
    need(outcome['attempt']==V11_G5_ATTEMPT and outcome['receipt_sha256']==V11_G5_ANCHORS['receipt']['sha256'],'generation5 fixed actual attempt/receipt')
    receipt=inputs.doc(V11_G5_ANCHORS['receipt'])
    need(same(receipt['command'],worker_argv) and receipt['cwd']==ROOT and
         receipt['runner_sha256']==recipe['runner']['sha256']==legacy['RUNNER_SHA'] and
         same(receipt['executable'],recipe['python']),'generation5 actual command/runner/executable')
    need(type(receipt['exit_code'])is int and receipt['exit_code']==0 and receipt['failure']is None and
         receipt['status']==outcome['runner_status']==outcome['status']=='command_passed_not_proof_accepted' and
         outcome['usable_as_origin']is False,'generation5 exact successful preservation status')
    flags(receipt)
    policy={'lock':'/workspace/.proof-linux/proof.lock','reserve_bytes':7*2**30,'rss_cap_bytes':2*2**30,'sampling_seconds':0.1,'timeout_seconds':600}
    need(same(recipe['policy'],policy),'generation5 unchanged600s2GiB7GiB policy')
    receipt_policy={k:v for k,v in policy.items()if k!='lock'}
    receipt_policy.update(admission='headroom >= RSS cap + reserve',live='headroom >= reserve; summed process-group RSS <= cap',
                          warning='sampling is not an allocation reservation or hard cgroup limit')
    need(same(receipt['policy'],receipt_policy),'generation5 actual receipt policy')
    outputs=[E+'/persistent-string-promotion-failure-v5/'+name for name in ('inventory-before.json','inventory-after.json','whole-failed-generation.tar.gz','archive-manifest.json')]
    need(recipe['job_evidence_root']==V11_G5_EVIDENCE_ROOT and same(recipe['expected_output_paths'],outputs) and
         same(receipt['expected_outputs'],outputs),'generation5 exact evidence and four output destinations')
    provenance=legacy['v11_pool_provenance'](inputs,history)
    need(same(provenance['manifest'],V11_G5_ANCHORS['manifest']) and same(provenance['archive'],V11_G5_ANCHORS['archive']),
         'generation5 separate whole failed V5 provenance')
    manifest=inputs.doc(V11_G5_ANCHORS['manifest'])
    expected_outputs={outputs[0]:manifest['inventory_before_sha256'],outputs[1]:manifest['inventory_after_sha256'],
                      outputs[2]:V11_G5_ANCHORS['archive']['sha256'],outputs[3]:V11_G5_ANCHORS['manifest']['sha256']}
    need(same(receipt['outputs'],expected_outputs),'generation5 complete output hash join')
    for path,sha in expected_outputs.items():inputs.raw({'path':path,'sha256':sha})
    need(same(job['launch_start'],V11_G5_ANCHORS['launch_start']),'generation5 exact launch-start')
    start=inputs.doc(job['launch_start'])
    need(start['schema']=='promotion_generation5_preservation_start_v1' and start['root_review_sha256']==argv[8],
         'generation5 observed root source selection')
    preflight=inputs.doc(V11_G5_ANCHORS['preflight']);flags(preflight)
    need(preflight['schema']=='promotion_generation5_preservation_preflight_v1' and preflight['root_serial_slot_assigned']is True and
         same(preflight['command_argv'],worker_argv) and same(preflight['policy'],policy),'generation5 actual source-bound preflight')
    v11_generation5_controls(job,preflight,receipt,inputs.doc(V11_G5_ANCHORS['root_actual']),legacy)
    expected_inputs={}
    def merge(mapping):
        need(type(mapping)is dict,'generation5 finite input component')
        for path,sha in mapping.items():
            need(path not in expected_inputs or expected_inputs[path]==sha,'generation5 conflicting input hash')
            expected_inputs[path]=sha
    merge(preflight['checked_inputs']);merge(recipe['exact_input_sha256'])
    merge({argv[7]:argv[8],argv[5]:argv[6],job['launch_start']['path']:job['launch_start']['sha256']})
    for path in (V11_G5_ANCHORS['preflight']['path'],V11_G5_OUTER+'/group-absence.json'):merge({path:receipt['inputs'][path]})
    need(len(preflight['checked_inputs'])==2547 and len(recipe['exact_input_sha256'])==2482 and len(expected_inputs)==2550 and
         same(receipt['inputs'],expected_inputs),'generation5 exact complete2550 input union')
    v10_historical_checked_map(inputs,expected_inputs,legacy,history)


def v11_generation5_collected_pair(inputs,job,legacy,history):
    v11_history_require_activation()
    need(v11_generation5_job(job) and job['outcome_schema']==V11_G5_OUTCOME_SCHEMA and
         job['role']=='whole_failed_generation_preservation' and type(job['session_id'])is int and job['session_id']==64642 and
         type(job['exit_code'])is int and job['exit_code']==0 and job['preservation']is None,'only exact successful generation5 archive64642')
    for name in ('collection','outcome','launch_start'):
        need(same(job[name],V11_G5_ANCHORS[name]),'generation5 fixed observed '+name)
    collection=inputs.doc(job['collection']);outcome=inputs.doc(job['outcome'])
    exact(outcome,'schema started_utc finished_utc outer_exit_code status command_argv attempt receipt_sha256 runner_status proof_acceptance usable_as_origin full_port_complete','generation5 exact outer outcome')
    need(outcome['schema']==V11_G5_OUTCOME_SCHEMA and type(outcome['outer_exit_code'])is int and outcome['outer_exit_code']==0,
         'generation5 successful actual outer terminal')
    flags(collection);flags(outcome)
    argv=v11_generation5_template_argv(inputs,legacy,history)
    v11_generation5_collection_validator(inputs.raw(fixed('post')))(collection,argv,outcome)
    refusal=inputs.doc(V11_G5_ANCHORS['timestamp_refusal'])
    need(refusal['chunk_id']=='c840e4' and type(refusal['exit_code'])is int and refusal['exit_code']==1 and
         'ValueError: poll fields' in refusal['output'],'generation5 original timestamp-validator refusal retained')
    inputs.raw(V11_G5_ANCHORS['root_confirmation_source'])
    root=inputs.doc(V11_G5_ANCHORS['root_actual'])
    need(root['schema']=='promotion_generation5_preservation_root_actual_review_v1' and root['issuer']=='root' and
         root['actual_tool_session']==64642 and root['actual_terminal_chunk']=='4282c6' and root['actual_terminal_exit_code']==0 and
         root['full_actual_dispatch_start_all_polls_terminal_verified']is True and root['whole_failed_generation_preserved']is True and
         root['originals_unchanged_during_preservation']is True,'generation5 root actual preservation review')
    need(root['per_poll_local_recorded_utc_available']is False and root['per_poll_clock_chronology_claimed']is False and
         root['archive_digest_rechecked']is True and root['archive_independently_decoded_by_root']is False and
         root['failed_generation_usable_as_origin']is False and root['kernel_audit_performed']is False,
         'generation5 untimed-poll and archive review scope retained')
    flags(root)
    need(root['archive_manifest_sha256']==V11_G5_ANCHORS['manifest']['sha256'] and
         root['archive']['path']==V11_G5_ANCHORS['archive']['path'] and root['archive']['sha256']==V11_G5_ANCHORS['archive']['sha256'] and
         root['archive']['bytes']==44407803 and root['archive_member_count']==13289 and root['raw_resource_samples']==120 and
         root['actual_archive_runner_inputs_hashed']==2550,'generation5 exact reviewed preservation counts')
    v10_historical_checked_map(inputs,root['checked_files'],legacy,history)
    v11_generation5_preservation_receipt(inputs,job,outcome,argv,legacy,history)
    need(utc(outcome['finished_utc'])<=utc(collection['recorded_utc'])<=utc(root['recorded_utc']),'generation5 retained terminal/root chronology')
    return collection,outcome
