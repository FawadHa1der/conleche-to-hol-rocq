import importlib.util,json
from pathlib import Path
p=Path(__file__).with_name('serializer_lengths.py')
s=importlib.util.spec_from_file_location('_fictional_serializer_lengths',p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
checks=0
def need(v):
 global checks
 assert v;checks+=1
for value in ({}, {'/ascii':7,'/unicode/é':'snow☃','quote':'"\\\n'}, [None,False,True,18446744073709551615], {'nested':{'x':[{'size':1}]}}):
 for pretty in (False,True):
  wanted=(json.dumps(value,sort_keys=True,indent=2 if pretty else None,separators=None if pretty else(',',':'),allow_nan=False)+'\n').encode()
  need(m.encoded_size(value,pretty)==len(wanted))
pins={'/fictional/a':'a'*64,'/fictional/z/nested':'b'*64}
rows={p:{'declared_sha256':h,'size':i+3}for i,(p,h)in enumerate(pins.items())}
r=m.conditional_lengths(pins,rows);low,high=r['forecasts'].values()
need(high['compact_inventory_bytes']>low['compact_inventory_bytes'])
need(high['each_compact_jsonl_bytes']>low['each_compact_jsonl_bytes'])
need(high['compact_boundary_capture_shape_for_same_path_set_bytes']>low['compact_boundary_capture_shape_for_same_path_set_bytes'])
need(low['compact_pinmap_bytes']==len((json.dumps(pins,sort_keys=True,separators=(',',':'),allow_nan=False)+'\n').encode()))
need(low['file_count']==2 and low['distinct_parent_paths']==3)
need(all(r[k]is False for k in ('complete_actual_identity_rows_supplied','all_later_controls_counted','current_payload_contents_read','actual_capture_or_summary_called','phase_budget_admitted','execution_authorization','proof_acceptance','full_port_complete')))
for bad in ({}, {p:{'declared_sha256':h,'size':True}for p,h in pins.items()}, {p:{'declared_sha256':'0'*64,'size':3}for p in pins}):
 try:m.conditional_lengths(pins,bad)
 except ValueError:checks+=1
 else:raise AssertionError('invalid fictional census accepted')
print({'fictional_serializer_checks':checks,'actual_observation':False,'full_port_complete':False})
