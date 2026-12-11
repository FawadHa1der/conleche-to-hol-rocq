"""Held integration fragments; no top-level operational behavior."""


def full_prepare(source,binding,buffers):
    need(digest(source)==MATERIALIZER_SHA,'exact reviewed V3 source buffer')
    module={'__name__':'_exact_checked_boundary_prepare','__file__':str(MATERIALIZER)}
    exec(compile(source,str(MATERIALIZER),'exec',dont_inherit=True,optimize=0),module)
    returned=module['prepare'](binding,buffers)
    need(type(returned)is tuple and len(returned)==7,'complete production prepare return')
    result=returned[0];exact(result,PREPARATION_FIELDS,'production preparation result')
    need(result['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','production preparation schema')
    for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):
        need(result[k]is False,'preparation result authority '+k)
    history_raw=encode(result['history']);result_raw=encode(result)
    history_ref=ref(DEST/'post-disposition-history.json',digest(history_raw))
    need(result['history_ref']==history_ref,'exact production history reference')
    original=binding['input_refs'];complete=result['complete_input_refs']
    need(type(complete)is dict and complete=={**original,history_ref['path']:history_ref['sha256']},'production complete input map unchanged except exact returned history')
    memory=returned[1]
    need(type(memory.pins)is dict and memory.pins==complete and type(memory.buffers)is dict and set(memory.buffers)==set(complete),'complete returned preparation memory')
    need(all(memory.buffers[p]is raw for p,raw in buffers.items())and memory.buffers[history_ref['path']]==history_raw,'returned memory preserves captured bytes and exact generated history')
    summary,policy_raw=historical_summary_api(memory.pins,memory.buffers)
    summary['validate_summary'](result['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=memory.pins,physical_sizes=historical_summary_sizes(memory.pins,memory.buffers))
    return result,history_raw,result_raw


def replay_preparation(binding,original,retained,modules):
    builder=modules['builder'];same=modules['post']['same']
    need(all(retained.pins.get(p)==d for p,d in binding['input_refs'].items()),'expanded map must retain every original input')
    history_ref=builder['descriptor'](original['history_ref']);retained.raw(history_ref)
    expanded={**binding,'input_refs':dict(retained.pins)}
    returned=builder['prepare'](expanded,retained.buffers)
    need(type(returned)is tuple and len(returned)==7,'full production prepare return')
    prepared,memory,checked,legacy,plan,base,previous=returned
    need(set(prepared)==set(original),'complete preparation fields preserved')
    summary,policy_raw=historical_summary_api(retained.pins,retained.buffers)
    summary['compare_preparation_summaries'](original['historical_representation'],prepared['historical_representation'],policy_raw=policy_raw,original_physical_pins=original['complete_input_refs'],original_physical_sizes=historical_summary_sizes(original['complete_input_refs'],retained.buffers),expanded_physical_pins=dict(retained.pins),expanded_physical_sizes=historical_summary_sizes(retained.pins,retained.buffers))
    for key in original:
        if key=='historical_representation':continue
        need(same(prepared[key],dict(retained.pins)if key=='complete_input_refs'else original[key]),'full preparation changed original field '+key)
    need(same(prepared['complete_input_refs'],dict(retained.pins))and same(dict(memory.pins),dict(retained.pins)),'production preparation cannot introduce unchecked leaves')
    need(retained.raw(history_ref)==builder['encode'](prepared['history']),'exact unchanged returned history bytes')
    return prepared,checked,legacy,base


def compare_prepared(result,original,pins,buffers):
    exact(result,PREPARATION_FIELDS,'complete production preparation result');exact(original,PREPARATION_FIELDS,'root accepted original preparation')
    need(result['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','unchanged production preparation schema')
    summary,policy_raw=historical_summary_api(pins,buffers)
    summary['compare_preparation_summaries'](original['historical_representation'],result['historical_representation'],policy_raw=policy_raw,original_physical_pins=original['complete_input_refs'],original_physical_sizes=historical_summary_sizes(original['complete_input_refs'],buffers),expanded_physical_pins=pins,expanded_physical_sizes=historical_summary_sizes(pins,buffers))
    for k in PREPARATION_FIELDS.split():
        if k not in ('complete_input_refs','historical_representation'):need(encode(result[k])==encode(original[k]),'expanded preparation changes original field '+k)
    need(result['complete_input_refs']==pins,'expanded preparation exact complete map')
    for k in ('physical_identity_or_current_absence_observed','gate_issued','compiler_launch_authorized','proof_acceptance','full_port_complete'):need(result[k]is False,'pure preparation authority '+k)
    raw=encode(result['history']);need(result['history_ref']==ref(HISTORY,digest(raw))and buffers[str(HISTORY)]==raw,'existing history exact bytes; never rewrite')


def validate_materialized_summary(materialized,pins,buffers):
    need(type(materialized)is dict and type(materialized.get('checked_boundary'))is dict,'materialized checked boundary summary')
    summary,policy_raw=historical_summary_api(pins,buffers)
    summary['validate_summary'](materialized['checked_boundary']['historical_representation'],policy_raw=policy_raw,phase_mode='prepare+validate',physical_pins=pins,physical_sizes=historical_summary_sizes(pins,buffers))
