"""Exact retained controls for failed V5 session73700; no live observations."""
V11_FAILED_CONTROL_HISTORY = {
    'path': E+'/persistent-string-promotion-generation5-preservation-metadata-v1/history.json',
    'sha256': 'f1bf116668eb1c75d3dcc5bc1025a484e8eb024320a7d45ac801c487586b2113'}

def v11_failed_job_controls(inputs,job,legacy):
    need(type(job['session_id'])is int and job['session_id']==73700 and
         job['role']=='ordinary_proof_or_audit' and type(job['exit_code'])is int and job['exit_code']==1,
         'exact retained V5 job for control closure')
    for key,value in V11_FAILED_JOB_ANCHORS.items():
        need(same(job[key],value),'exact V5 control observation anchor '+key)
    history=inputs.doc(V11_FAILED_CONTROL_HISTORY)
    need(history['schema']=='persistent_string_promotion_generation5_preservation_history_v1' and
         type(history['actual_session'])is int and history['actual_session']==73700 and
         type(history['actual_exit_code'])is int and history['actual_exit_code']==1 and
         same(history['root_failure_metadata'],V11_FAILURE_METADATA) and
         same(history['actual_tool_collection'],V11_FAILED_JOB_ANCHORS['collection']),
         'exact retained V5 control metadata identity')
    flags(history,('fresh_current_absence_observed','compiler_launch_authorized','proof_acceptance','full_port_complete'))
    expected=[105111,105113,105114,105115,105205]
    need(same(history['new_controls'],expected) and same(job['control_pids'],expected),
         'all five observed V5 launcher ancestry and receipt-parent controls required')
    rows=history['observed_per_attempt_control_rows']
    need(type(rows)is list and [row['pid']for row in rows]==[105115,105114,105113,105111],
         'exact V5 raw observed launcher ancestry')
    excluded=history['excluded_persistent_executor']
    need(excluded['observed_parent_boundary']is True and type(excluded['pid'])is int and excluded['pid']==599,
         'only shared observed executor boundary excluded')
    preflight=inputs.doc(history['prior_preflight']);flags(preflight)
    need(preflight['schema']=='persistent_string_promotion_recovery_launch_preflight_v7',
         'retained V5 preflight schema')
    observed={row['pid']:row for row in preflight['prior_group_scan']['observations']}
    for index,row in enumerate(rows):
        parsed=legacy['parse_proc_stat'](row['raw_stat'],row['pid'])
        for key in ('pid','ppid','pgrp','start_ticks','state'):
            need(same(row[key],parsed[key]),'V5 retained raw ancestry identity '+key)
        need(row['ppid_from_raw_stat']==parsed['ppid'] and
             row['ppid']==(rows[index+1]['pid']if index+1<len(rows)else 599),
             'V5 observed ancestry linkage')
        need(row['pid']in observed and observed[row['pid']]['raw_stat']==row['raw_stat'],
             'V5 ancestry joined to original retained preflight scan')
    metadata=inputs.doc(V11_FAILURE_METADATA)
    need(same(metadata['observed_command_parent_pids'],[105205]) and
         len(history['new_leaders'])==115 and all(type(row['ppid'])is int and row['ppid']==105205 for row in history['new_leaders']),
         'producer control derives from all115 actual receipt parents')
    need(type(history['command_receipts'])is list and len(history['command_receipts'])==115 and
         all(type(value)is dict and set(value)=={'label','path','sha256'} and type(value['label'])is str for value in history['command_receipts']),
         'V5 labeled retained receipt descriptors')
    receipt_refs=[{key:value[key]for key in ('path','sha256')}for value in history['command_receipts']]
    need(same(receipt_refs,job['receipt_refs']) and
         type(job['actual_command_count'])is int and job['actual_command_count']==115 and job['all_command_receipts_listed']is True,
         'V5 complete retained receipt vector joined to control closure')
    start=inputs.doc(job['launch_start'])
    need(type(start['launcher_pid'])is int and start['launcher_pid']==rows[0]['pid'],
         'V5 observed launch-start launcher identity')
    return expected
