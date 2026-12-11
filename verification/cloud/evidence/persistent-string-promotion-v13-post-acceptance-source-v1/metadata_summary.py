"""Pure metadata integration fragment; caller supplies its authenticated reader.

No filesystem, provider, payload reread, acceptance creation or census shortcut.
"""


def summary_need(value,message):
    if not value:raise ValueError(message)


def load_metadata_summary(read_raw,physical_pins):
    summary_need(type(physical_pins)is dict,'complete authenticated physical pin map')
    retained={}
    for value in (HISTORICAL_SUMMARY_SOURCE,HISTORICAL_SUMMARY_POLICY):
        summary_need(type(value)is dict and set(value)=={'path','sha256'},'exact fixed summary descriptor')
        path,sha=value['path'],value['sha256']
        summary_need(physical_pins.get(path)==sha,'summary implementation is an authenticated physical pin')
        raw=read_raw(value)
        summary_need(type(raw)is bytes and len(raw)<=16*2**20 and hashlib.sha256(raw).hexdigest()==sha,'exact bounded summary metadata bytes')
        retained[path]=raw
    path=HISTORICAL_SUMMARY_SOURCE['path']
    namespace={'__name__':'_exact_metadata_historical_summary_contract','__file__':path}
    exec(compile(retained[path],path,'exec',dont_inherit=True,optimize=0),namespace)
    summary_need(namespace['POLICY_SHA256']==HISTORICAL_SUMMARY_POLICY['sha256'],'exact fixed policy binding')
    return namespace,retained[HISTORICAL_SUMMARY_POLICY['path']]


def authenticated_inventory_sizes(subset,physical_pins,inventory):
    summary_need(type(subset)is dict and type(physical_pins)is dict and type(inventory)is dict,'authenticated pin and inventory maps')
    summary_need(set(inventory)==set(physical_pins),'complete authenticated inventory domain')
    sizes={}
    for path,sha in subset.items():
        summary_need(physical_pins.get(path)==sha,'original subset retains every physical hash')
        row=inventory[path]
        summary_need(type(row)is dict and row['path']==path and row['expected_sha256']==sha,'inventory row binds exact path and pin')
        size=row['identity']['size']
        summary_need(type(size)is int and size>=0,'authenticated primitive inventory size')
        sizes[path]=size
    return sizes


def validate_initial_preparation_summary(prepared,physical_pins,inventory,history_raw,read_raw):
    summary_need(prepared['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','exact original V13 preparation schema')
    history_ref=prepared['history_ref'];path,sha=history_ref['path'],history_ref['sha256']
    summary_need(path not in physical_pins,'initial capture reserves one generated history slot')
    complete={**physical_pins,path:sha}
    summary_need(type(prepared['complete_input_refs'])is dict and prepared['complete_input_refs']==complete,'exact original inputs plus generated history')
    summary_need(type(history_raw)is bytes and hashlib.sha256(history_raw).hexdigest()==sha,'same authenticated generated history bytes')
    sizes=authenticated_inventory_sizes(physical_pins,physical_pins,inventory)
    sizes[path]=len(history_raw)
    summary,policy_raw=load_metadata_summary(read_raw,complete)
    summary['validate_summary'](prepared['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=complete,physical_sizes=sizes)


def validate_writer_summary_metadata(original,binding,materialized,physical_pins,inventory,read_raw):
    summary_need(original['schema']=='persistent_string_promotion_v13_boundary_preparation_v1','exact original V13 preparation schema')
    history_ref=original['history_ref']
    original_pins={**binding['input_refs'],history_ref['path']:history_ref['sha256']}
    summary_need(type(original['complete_input_refs'])is dict and original['complete_input_refs']==original_pins,'original complete input map is exact binding plus history')
    old_sizes=authenticated_inventory_sizes(original_pins,physical_pins,inventory)
    all_sizes=authenticated_inventory_sizes(physical_pins,physical_pins,inventory)
    summary,policy_raw=load_metadata_summary(read_raw,physical_pins)
    summary['validate_summary'](original['historical_representation'],policy_raw=policy_raw,phase_mode='prepare-only',physical_pins=original_pins,physical_sizes=old_sizes)
    summary_need(type(materialized)is dict and type(materialized.get('checked_boundary'))is dict,'materialized checked boundary object')
    final_summary=materialized['checked_boundary']['historical_representation']
    summary['validate_summary'](final_summary,policy_raw=policy_raw,phase_mode='prepare+validate',physical_pins=physical_pins,physical_sizes=all_sizes)
    return final_summary
