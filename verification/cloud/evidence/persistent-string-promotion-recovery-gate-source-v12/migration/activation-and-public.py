def v12_require_activation():
    require(V12_STATUS=='SOURCE_CANDIDATE' and
            set(V12_STATIC_PROVENANCE)=={'canonical_promotion','v6_root_preservation_disposition',
             'v6_independent_preservation_review','v6_whole_generation_manifest','v6_preservation_collection',
             'v6_root_actual_review','v6_source_root_review','v6_source_peer_review'} and
            all(value is not None for value in V12_STATIC_PROVENANCE.values()),
            'HELD V12 source: completed static preservation/promotion bindings unresolved')
    for value in V12_STATIC_PROVENANCE.values():v10_ref(value)

def v12_pool_provenance(reader,history):
    v12_static_provenance(reader)
    result=_v12_pool_provenance(reader,history)
    require(same_json(result['manifest'],V12_STATIC_PROVENANCE['v6_whole_generation_manifest']),
            'V12 dynamic history differs from static V6 preservation')
    return result

def v12_prior_pool_provenance(reader,history):
    provenance=v12_pool_provenance(reader,history)
    mode='snapshot' if hasattr(reader,'file') else 'bound'
    return v11_pool_provenance(V12PoolHistoricalSourceView(reader,mode,provenance),history)

def v12_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance):
    v12_static_provenance(snapshot)
    require(same_json(new_pool_provenance['manifest'],V12_STATIC_PROVENANCE['v6_whole_generation_manifest']),
            'V12 current recipe requires bound V6 provenance')
    return _v12_verify_current_recipe(snapshot,recovery,historical,loop_provenance,pool_provenance,new_pool_provenance)
