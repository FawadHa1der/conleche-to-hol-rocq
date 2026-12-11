"""Pure conditional arithmetic on caller-authenticated per-path byte sizes.

No filesystem, hashing, archive, provider, admission or actual observation.
The chunk-join number is a source-derived upper envelope, not measured RSS.
"""
MAX_FILES=16384
LEAF_LIMIT=268435456
PHYSICAL_LIMIT=2147483648
INDEX_BYTES=16777216
WORK_BYTES=50331648
DERIVED_BYTES=132759064
PROVIDER_PHYSICAL_MAX=PHYSICAL_LIMIT-INDEX_BYTES-WORK_BYTES-DERIVED_BYTES

def phase_envelope(sizes,stage):
    if type(sizes)is not dict or not sizes:raise ValueError('complete nonempty authenticated size map')
    if stage not in ('capture','preparation','capsule_U','boundary','writer'):raise ValueError('explicit physical stage')
    for path,size in sizes.items():
        if type(path)is not str or not path.startswith('/')or type(size)is not int or size<0:
            raise ValueError('exact per-path nonnegative integer size')
    reserve={'capture':1,'preparation':0,'capsule_U':2,'boundary':1,'writer':0}[stage]
    prefix=0;peak=0;peak_path=None
    for path,size in sorted(sizes.items()):
        candidate=prefix+2*size
        if candidate>peak:peak=candidate;peak_path=path
        prefix+=size
    largest=max(sizes.values())
    return {
      'schema':'promotion_v13_conditional_physical_phase_envelope_v1','stage':stage,
      'file_count':len(sizes),'reserved_future_slots':reserve,'count_with_reserve':len(sizes)+reserve,
      'physical_bytes':prefix,'largest_leaf_bytes':largest,
      'count_bound_satisfied':len(sizes)+reserve<=MAX_FILES,
      'leaf_bound_satisfied':largest<=LEAF_LIMIT,
      'physical_aggregate_bound_satisfied':prefix<=PHYSICAL_LIMIT,
      'nominal_provider_charge_bytes':prefix+INDEX_BYTES+WORK_BYTES+DERIVED_BYTES,
      'nominal_provider_margin_bytes':PROVIDER_PHYSICAL_MAX-prefix,
      'nominal_provider_bound_satisfied':prefix<=PROVIDER_PHYSICAL_MAX,
      'sorted_first_pass_chunk_join_upper_envelope_bytes':peak,
      'sorted_first_pass_envelope_leaf':peak_path,
      'envelope_excludes_bootstrap_and_external_raw_buffers':True,
      'conditional_on_authenticated_sizes_and_exact_integrated_retained_reader':True,
      'current_stat_or_payload_observation_performed':False,
      'actual_peak_memory_measured':False,'whole_python_heap_or_rss_bound_proved':False,
      'all_later_controls_counted':False,'complete_phase_budget_admitted':False,
      'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
