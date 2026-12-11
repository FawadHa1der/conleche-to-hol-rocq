"""Independent pure arithmetic edge cases; fictional size maps only."""
import ast,hashlib,json
from pathlib import Path
D=Path(__file__).parent;S=D.parent/'phase_arithmetic.py'
raw=S.read_bytes();sha=hashlib.sha256(raw).hexdigest()
assert sha=='2916d8b0657b98d83aae366ba41ffa0ff1860b05c9b38f23c6a8d1f40e81ee07'
tree=ast.parse(raw);assert not any(isinstance(n,(ast.Import,ast.ImportFrom))for n in ast.walk(tree))
ns={};exec(compile(raw,str(S),'exec'),ns);fn=ns['phase_envelope'];checks=[]
def ok(value,label):
 assert value,label
 checks.append(label)
def rejected(sizes,stage='capture'):
 try:fn(sizes,stage)
 except ValueError:return True
 return False
ok(ns['MAX_FILES']==16384 and ns['LEAF_LIMIT']==268435456 and ns['PHYSICAL_LIMIT']==2147483648,'unchanged physical caps')
ok(ns['INDEX_BYTES']==16777216 and ns['WORK_BYTES']==50331648 and ns['DERIVED_BYTES']==132759064,'unchanged provider reservations')
ok(ns['PROVIDER_PHYSICAL_MAX']==1947615720,'independently subtracted provider physical maximum')
for stage,reserve in [('capture',1),('preparation',0),('capsule_U',2),('boundary',1),('writer',0)]:
 for count in [16384-reserve,16385-reserve]:
  sizes={f'/fictional/{i:05d}':0 for i in range(count)}
  row=fn(sizes,stage)
  ok(row['count_with_reserve']==count+reserve and row['reserved_future_slots']==reserve,'correct '+stage+' reserved count '+str(count))
  ok(row['count_bound_satisfied']is(count+reserve<=16384),'exact '+stage+' slot boundary '+str(count))
for total in [1947615719,1947615720,1947615721,2147483648,2147483649,10**100]:
 q,r=divmod(total,268435456);sizes={'/fictional/'+str(i):268435456 for i in range(min(q,9))}
 if q>9:sizes={'/fictional/huge':total}
 elif r:sizes['/fictional/remainder']=r
 row=fn(sizes,'writer')
 ok(row['physical_bytes']==total,'exact integer sum '+str(total))
 ok(row['physical_aggregate_bound_satisfied']is(total<=2147483648),'physical aggregate edge '+str(total))
 ok(row['nominal_provider_bound_satisfied']is(total<=1947615720)and row['nominal_provider_margin_bytes']==1947615720-total,'provider edge '+str(total))
for leaf in [0,268435456,268435457]:
 row=fn({'/fictional/leaf':leaf},'writer')
 ok(row['leaf_bound_satisfied']is(leaf<=268435456),'leaf edge '+str(leaf))
for sizes,peak,path in [({'/b':1,'/a':9},18,'/a'),({'/b':9,'/a':1},19,'/b'),({'/b':1,'/a':2},4,'/a'),({'/a':0},0,None)]:
 before=dict(sizes);row=fn(sizes,'capture')
 ok(row['sorted_first_pass_chunk_join_upper_envelope_bytes']==peak and row['sorted_first_pass_envelope_leaf']==path,'sorting/prefix/zero peak '+repr(sizes))
 ok(sizes==before,'caller fictional size map unchanged '+repr(sizes))
for value in [None,[],{}, {'relative':1},{'/x':True},{'/x':-1},{'/x':1.0},{'/x':'1'},{1:1}]:
 ok(rejected(value),'invalid size input rejected '+repr(value))
for stage in [None,False,0,'guard','Capture']:
 ok(rejected({'/x':1},stage),'unknown stage rejected '+repr(stage))
false_fields=['current_stat_or_payload_observation_performed','actual_peak_memory_measured','whole_python_heap_or_rss_bound_proved','all_later_controls_counted','complete_phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete']
for stage in ['capture','preparation','capsule_U','boundary','writer']:
 row=fn({'/fictional/x':1},stage)
 ok(all(row[k]is False for k in false_fields),'no actual/admission/proof authority '+stage)
 ok(row['envelope_excludes_bootstrap_and_external_raw_buffers']is True and row['conditional_on_authenticated_sizes_and_exact_integrated_retained_reader']is True,'explicit conditional exclusions '+stage)
class Stage(str):pass
ok(fn({'/fictional/x':1},Stage('capture'))['reserved_future_slots']==1,'documented str-subclass stage behavior')
report={'schema':'promotion_v13_phase_arithmetic_independent_review_v1','reviewer':'/root/phase_admission/raw_lifetimes','source':{'path':str(S),'sha256':sha},'source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'scope':'Pure function on fictional integer size maps; no production selected map, stat, payload, provider or operational main.','limitations':['Caller authenticates complete canonical per-path sizes; this arithmetic helper does not authenticate them.','Raw chunk/join result is an upper envelope excluding bootstrap and other metadata, not measured RSS or a total memory guarantee.','Stage membership accepts str subclasses; parent informed. This does not alter arithmetic with its fixed literal stage callers.'],'current_observation_performed':False,'complete_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'review.json').open('x')as f:json.dump(report,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'checks':len(checks),'source_sha256':sha,'review_sha256':hashlib.sha256((D/'review.json').read_bytes()).hexdigest(),'complete_phase_budget_admitted':False,'full_port_complete':False},sort_keys=True))
