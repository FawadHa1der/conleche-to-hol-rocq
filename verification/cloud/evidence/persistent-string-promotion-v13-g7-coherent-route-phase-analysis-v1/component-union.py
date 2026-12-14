#!/usr/bin/env python3
"""Inspect the finite runtime component union; never generate operational maps."""
from pathlib import Path
import ast,hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1';V=E/'persistent-string-promotion-v13-g7-coherent-route-source-v2'
pins={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,wanted):
 raw=path.read_bytes();assert sha(raw)==wanted,str(path)
 pins[str(path)]={'sha256':wanted,'bytes':len(raw)};return raw
def doc(path,wanted):return json.loads(read(path,wanted))
base=doc(O/'analysis-v1.json','cff626771a791b5e9c63ac57e503f776b504d3c1943dcb9698c3a546ffd1d20f')
reg=doc(V/'regression.json','0159663538df097e8fec02bea4199053cb2fa0bcbd69447d19d70bb001a14456')
held={}
for name,pin in reg['held_outputs'].items():
 raw=read(Path(pin['path']),pin['sha256']);assert len(raw)==pin['bytes'];held[name]=raw
assert sum(map(len,held.values()))==751528
plan=json.loads(held['plan']);assert len(plan['source_inputs'])==893
assert sha(held['plan'])==base['conditional893_serialization']['forecast_plan_sha256']
assert len(held['plan'])==base['conditional893_serialization']['forecast_plan_bytes']
oldplan=doc(C/'persistent-string-promotion-launcher-candidate-v13.json','0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498')
decl=doc(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447')
matraw=read(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
def assignment(raw,name):
 nodes=[n for n in ast.parse(raw).body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)]
 assert len(nodes)==1;return ast.literal_eval(nodes[0].value)
refs=assignment(matraw,'SOURCES');helpers=assignment(held['guard'],'HELPERS')
oldroot=doc(Path(refs['source_root'][0]),refs['source_root'][1])
outputs=reg['derivation']['predicted_output_content'];peer=reg['derivation']['future_combined_peer']
assert peer['sha256'] is None
def unite(maps):
 result={}
 for m in maps:
  for p,h in m.items():
   assert p not in result or result[p]==h,p
   result[p]=h
 return result
helpermap={str(C/(name+'.py')):h for name,h in helpers.items()}
newdirect={outputs[k]['path']:outputs[k]['sha256'] for k in ['plan','guard','outer']}
newdirect[peer['path']]=None
prepared={refs[k][0]:refs[k][1] for k in ['prepared_context','prepared_context_root','prepared_context_peer']}
newguard=unite([plan['source_inputs'],newdirect,helpermap])
newmat=unite([newguard,prepared])
olddirect={refs[k][0]:refs[k][1] for k in ['plan','guard','outer','source_peer']}
oldmat=unite([oldplan['source_inputs'],olddirect,helpermap,prepared])
assert len(newguard)==898 and len(newmat)==901 and len(oldmat)==900
assert all(oldroot['checked_files'].get(p)==h for p,h in oldmat.items())
assert all(plan['source_inputs'].get(p)==h for p,h in oldplan['source_inputs'].items())
extras={p:h for p,h in oldroot['checked_files'].items() if p not in oldmat}
assert all(decl['input_refs'].get(p)==h for p,h in extras.items())
assert not(set(newmat)&set(base['five_optional_new_design_provenance_leaves']))
# A cardinality/encoding lower component, not a supplied future map: the one
# unresolved peer hash remains null, with only its required64-hex width used.
assert all(p.isascii() for p in newmat)
assert all(h is None or len(h)==64 for h in newmat.values())
compact_map_min=2+max(0,len(newmat)-1)+sum(len(json.dumps(p).encode())+1+66 for p in newmat)
report={
 'schema':'promotion_v13_g7_minimal_runtime_component_union_addendum_v1',
 'checked_source_metadata':pins,'source_metadata_analysis_passed':True,
 'actual_held893_output_bytes':751528,'actual_held893_plan_bytes':167465,'forecast_confirmed_by_separate_held_source_generation':True,
 'canonical_targets_placed_or_observed_here':False,'operational_sources_executed_or_imported':False,
 'new_plan_source_input_count':893,'new_guard_required_component_count':898,'new_MAT_required_component_count':901,
 'old_MAT_required_component_count':900,'new_MAT_requirement_recipe':'plan.source_inputs union plan/guard/outer/source_peer union HELPERS union prepared_context/prepared_context_root/prepared_context_peer; identical path/hash pairs coalesce.',
 'new_required_component_map_with_unresolved_peer_hash_null':newmat,
 'unresolved_peer':peer,'guard_is_subset_of_MAT':set(newguard)<=set(newmat),
 'old_root_checked_map_count':len(oldroot['checked_files']),'old_root_extra_map_count':len(extras),
 'old_root_extra_pairs_retained_in_original_SC':extras,
 'old_extra_pairs_not_removed_from_SC':True,'component901_is_not_total_SC_count':True,
 'no_new_offline_repair_provenance_in_runtime_union':True,
 'new_root_checked_map_compact_JSON_lower_component_bytes':compact_map_min,
 'new_root_map_lower_component_conditions':'Future root source record retaining these concrete901 requirements must encode this many distinct ASCII path keys and64-hex digest values. This is only the compact checked_files map lower component; record headers, peer bytes, MAT source/reviews and other controls remain additional. No future peer digest or operational root map is produced.',
 'physical_floor_with_held_four_only':1879911797,'physical_count_floor_with_held_four_only':15725,
 'future_total_SC_count':None,'future_total_SC_bytes':None,'future_full_U_K_R_bytes':None,
 'resource_headroom_is_distinct_from_provider_input_cap':True,'fresh_resource_or_absence_observed':False,
 'final_route_feasibility_or_impossibility_proved':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'component-union-v1.json').open('xb') as f:f.write(raw)
print(json.dumps({'report_sha256':sha(raw),'report_bytes':len(raw),'metadata_pins':len(pins),'old_MAT':len(oldmat),'new_guard':len(newguard),'new_MAT':len(newmat),'old_root_map':len(oldroot['checked_files']),'old_extra_pairs_retained':len(extras),'compact_root_checked_map_lower_component':compact_map_min,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
