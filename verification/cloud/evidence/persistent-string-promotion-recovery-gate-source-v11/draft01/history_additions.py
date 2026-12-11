"""HELD helper additions; one exact observed stopped-command exception."""
V11_HELPER_STATUS = 'HELD'
V11_HISTORY_ACTUAL_BINDINGS = {'generation5_command_template':None,'generation5_source_root_review':None,
 'generation5_source_peer_review':None,'generation5_whole_manifest':None,
 'generation5_preservation_disposition':None,'generation5_independent_preservation_review':None,
 'canonical_promotion':None,'final_history':None,'fresh_absence':None,'final_boundary_review':None}
V11_FAILURE_METADATA = {'path':CLOUD+'/persistent-string-promotion-v5-failure-root-metadata-disposition-v1.json',
 'sha256':'e4b5843198db776bafa6c439f156937501eca072faeebc172383422b20faf014'}
V11_FAILED_RECEIPT = {'path':'/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/20261211T004428-c1c4fa7826354c8c8b371eda175837ea/receipt.json',
 'sha256':'65d940393f00dbb895a6f6076244c504dde2bb930718155444ba872529e852ad'}
V11_FAILED_JOB_ANCHORS = {
 'collection':{'path':E+'/persistent-string-promotion-gate-materialization-root-launch-v5/guard-tool-terminal-collection.json','sha256':'f5cdf9d3b81aa72f68b78e6682891853b1f1da1c7aefe2bced6b80d5df7b6a80'},
 'outcome':{'path':E+'/persistent-string-promotion-actual-launch-v5/outer-outcome.json','sha256':'9a905ef159ee183e24f1b41e8c505c67e990df0356f966bd42a1eb2525e79649'},
 'launch_start':{'path':E+'/persistent-string-promotion-actual-launch-v5/launch-start.json','sha256':'1517435cad7d542319cee34767303e2f3a6480904483956d16c85874391951ad'},
}
V11_POOL_CHECKED_SOURCE = ROOT+'/rocq/AguaLArenaPoolCopy0.v'
V11_POOL_CHECKED_BEFORE = E+'/pool-copy0-body-reduction-repair-source-v1/before/AguaLArenaPoolCopy0.v'
V11_POOL_CHECKED_OLD = '31b28fa5d3ce18ed663188c376c601727b74afc568075b0997d8c0092a0dc280'

def v11_history_require_activation():
    need(V11_HELPER_STATUS=='REVIEWED_SUCCESSOR' and
         all(value is not None for value in V11_HISTORY_ACTUAL_BINDINGS.values()),
         'HELD V11 helper: generation5 route and actual boundary bindings unresolved')

def v11_receipt_exit(inputs, job, receipt_ref, receipt):
    code=receipt['exit_code']
    if type(code) is int and code>=0:
        return nat(code,'later receipt exit')
    need(type(code) is int and code==-15,'only exact retained signal15 command exit is added')
    need(type(job['session_id']) is int and job['session_id']==73700 and
         job['role']=='ordinary_proof_or_audit' and type(job['exit_code']) is int and job['exit_code']==1 and
         type(job['actual_command_count']) is int and job['actual_command_count']==115 and
         job['all_command_receipts_listed'] is True,'exact failed V5 job for stopped receipt')
    need(same(ref(receipt_ref),V11_FAILED_RECEIPT),'exact retained failed receipt descriptor')
    metadata=inputs.doc(V11_FAILURE_METADATA)
    need(metadata['schema']=='persistent_string_promotion_v5_failure_root_metadata_disposition_v1' and
         metadata['issuer']=='root' and type(metadata['actual_tool_session']) is int and metadata['actual_tool_session']==73700 and
         metadata['actual_tool_terminal_collected'] is True and type(metadata['actual_tool_terminal_exit_code']) is int and
         metadata['actual_tool_terminal_exit_code']==1 and metadata['exact_reviewed_guard_dispatch_and_all_actual_returns_verified'] is True and
         type(metadata['command_receipt_count']) is int and metadata['command_receipt_count']==115 and
         same(metadata['failure_receipt'],V11_FAILED_RECEIPT),'exact pinned observed-failure disposition')
    for key in ('whole_failed_generation_archived','complete_control_union_accepted','fresh_current_absence_observed',
                'kernel_audit_performed','failed_generation_reusable_or_accepted','proof_acceptance','full_port_complete'):
        need(metadata[key] is False,'historical metadata cannot be upgraded '+key)
    checked=metadata['checked_files'];need(type(checked) is dict,'finite observed metadata map')
    for key,value in V11_FAILED_JOB_ANCHORS.items():
        need(same(job[key],value) and checked.get(value['path'])==value['sha256'],'exact observed failed-job '+key)
    prefix='/workspace/.proof-native/linux-persistent-string-promotion-v5/evidence/'
    expected={path:sha for path,sha in checked.items() if path.startswith(prefix) and path.endswith('/receipt.json')}
    need(len(expected)==115 and expected.get(V11_FAILED_RECEIPT['path'])==V11_FAILED_RECEIPT['sha256'],
         'complete pinned V5 command receipt census')
    need(type(job['receipt_refs']) is list and len(job['receipt_refs'])==115,'complete actual V5 receipt vector')
    actual={}
    for value in job['receipt_refs']:
        value=ref(value);need(value['path'] not in actual,'duplicate V5 receipt');actual[value['path']]=value['sha256']
    need(same(actual,expected),'V5 job selects exactly all115 retained actual receipts')
    stop=[{'pid':105627,'signal':15,'start_ticks':3927349}]
    need(receipt['status']=='resource_stopped' and receipt['failure']=='RuntimeError: wall time cap' and
         metadata['failure']==receipt['failure'] and metadata['failure_kind']=='supervised_compile_wall_time_cap_no_diagnostic_tactic_location' and
         metadata['failed_module']=='AguaLArenaPoolCopy0' and metadata['outer_status']=='producer_failed' and
         same(receipt['stop_action'],stop) and same(metadata['stop_action'],stop),'exact observed wall-cap stop')
    need(all(type(receipt['leader'][key]) is int and receipt['leader'][key]==value
             for key,value in {'pid':105627,'pgrp':105627,'ppid':105205,'start_ticks':3927349}.items()),'exact stopped leader identity')
    need(same(receipt['command'],['/workspace/.proof-native/opam/conleche-linux/bin/coqc','-q','-R','.','ConLeche','AguaLArenaPoolCopy0.v']) and
         receipt['cwd']=='/workspace/.proof-native/linux-persistent-string-promotion-v5','exact stopped command and cwd')
    policy={'admission':'headroom >= RSS cap + reserve','live':'headroom >= reserve; summed process-group RSS <= cap',
       'reserve_bytes':7*2**30,'rss_cap_bytes':4*2**30,'sampling_seconds':0.1,'timeout_seconds':300,
       'warning':'sampling is not an allocation reservation or hard cgroup limit'}
    need(same(receipt['policy'],policy),'unchanged actual compile resource policy')
    need(receipt['scope']=='command execution evidence only','stopped receipt scope')
    flags(receipt)
    # The exact receipt digest binds its executable identity. Runner identity,
    # collected output, receipt chronology, parent membership, leader union, and
    # terminal status equivalence retain their surrounding predicates. Never
    # normalize -15.
    return code

def v11_generation5_collected_pair(inputs, job, legacy, history):
    """No speculative generation5 schema/template fallback in this held draft."""
    v11_history_require_activation()
    raise ValueError('HELD: exact generation5 reviewed collection route not implemented')
