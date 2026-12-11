import importlib.util
from pathlib import Path
p=Path(__file__).with_name('phase_arithmetic.py')
s=importlib.util.spec_from_file_location('_phase_arithmetic_fictional_tests',p)
m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
checks=0
def need(v):
 global checks
 assert v;checks+=1
def rejects(sizes,stage):
 try:m.phase_envelope(sizes,stage)
 except ValueError:return True
 return False
# Every map below is fictional; no physical payload is touched.
a=m.phase_envelope({'/b':4,'/a':9,'/c':1},'capture')
need(a['physical_bytes']==14)
need(a['sorted_first_pass_chunk_join_upper_envelope_bytes']==18)
need(a['sorted_first_pass_envelope_leaf']=='/a')
need(a['count_with_reserve']==4)
need(m.phase_envelope({'/a':4,'/b':9,'/c':1},'capture')['sorted_first_pass_chunk_join_upper_envelope_bytes']==22)
need(m.PROVIDER_PHYSICAL_MAX==1947615720)
# A large fictional census crosses the provider threshold without changing caps.
a=m.phase_envelope({f'/leaf/{i:02d}':m.PROVIDER_PHYSICAL_MAX//8 for i in range(8)},'writer')
need(a['nominal_provider_bound_satisfied'])
b=m.phase_envelope({**{f'/leaf/{i:02d}':m.PROVIDER_PHYSICAL_MAX//8 for i in range(8)},'/extra':1},'writer')
need(not b['nominal_provider_bound_satisfied'] and b['physical_aggregate_bound_satisfied'])
need(m.phase_envelope({f'/x/{i}':0 for i in range(16383)},'capture')['count_bound_satisfied'])
need(not m.phase_envelope({f'/x/{i}':0 for i in range(16384)},'capture')['count_bound_satisfied'])
need(not m.phase_envelope({f'/x/{i}':0 for i in range(16383)},'capsule_U')['count_bound_satisfied'])
need(m.phase_envelope({f'/x/{i}':0 for i in range(16382)},'capsule_U')['count_bound_satisfied'])
need(m.phase_envelope({'/zero':0},'preparation')['sorted_first_pass_chunk_join_upper_envelope_bytes']==0)
need(not m.phase_envelope({'/over':m.LEAF_LIMIT+1},'writer')['leaf_bound_satisfied'])
for v in ({'/a':True},{'/a':-1},{'/a':1.5},{'relative':1},{}):need(rejects(v,'capture'))
need(rejects({'/a':1},'unrecognized'))
need(all(a[k]is False for k in ('actual_peak_memory_measured','whole_python_heap_or_rss_bound_proved','complete_phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete')))
print({'fictional_arithmetic_checks':checks,'no_physical_observation':True,'full_port_complete':False})
