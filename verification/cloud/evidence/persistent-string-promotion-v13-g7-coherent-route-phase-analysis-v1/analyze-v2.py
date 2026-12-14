#!/usr/bin/env python3
"""Finite source-only lower components; no operational sources imported/executed."""
from pathlib import Path
import ast
import hashlib
import json
R=Path('/workspace/conleche-to-hol-rocq'); C=R/'verification/cloud'; E=C/'evidence'
O=E/'persistent-string-promotion-v13-g7-coherent-route-phase-analysis-v1'
H=E/'persistent-string-promotion-v13-g7-coherent-route-source-v1'
G=E/'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
paths={
 'actual_v11_preservation':(E/'persistent-string-promotion-v13-retry-capture-actual-preservation-v1/inventory.json','0b1641fe0221aea94dba46b0c03eca358891118e91b6748fceb5f67587932685'),
 'census':(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/stat-census.json','125afcfd300e09973509d08ecf3c61f88b36c85789912b6f1f18912269e4e60b'),
 'declaration':(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'),
 'old_plan':(C/'persistent-string-promotion-launcher-candidate-v13.json','0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498'),
 'held_plan':(H/'held/plan-v14.json','e64238f7f87318737bece2273068ea4c7d1af9ee688280a2dfdac444a564bea0'),
 'held_helper':(H/'held/recovery_operational_v14.py','ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'),
 'held_outer':(H/'held/outer-v14.py','49be1ce264f7a3a7defc10fa7d3e051a78231146f308d688f9d15edafd86de7c'),
 'held_guard':(H/'held/guard-v14.py','3e8dbddbbfe0284803e7f5fc140e2a26aab182e91fa95a02eb4cf6bb6fb3e814'),
 'held_generation':(H/'regression.json','83c917b512d48f1da29cc6faefb9d8430c036077a617b03b95668b7e78739fa5'),
 'builder02':(H/'build.draft02.py','2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397'),
 'context_review':(H/'independent-v1/context-requirements.json','e6348d61901da19d7e0717fea18faf539da2adba6fee50fa5eeb73d5bdf94d37'),
 'MAT8':(E/'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py','5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71'),
 'initial_ledger':(E/'persistent-string-promotion-v13-initial-capture-retry-phase-source-v1/final-ledger-v1/ledger-v1.json','d86f95efe8b79db7859cef6fb3e3dade32accd2944192247968cb3334214593d'),
 'historical_final':(E/'persistent-string-promotion-v13-later-controls-size-source-v1/kr-independent-v1/final-review.json','c4cd9f5bab97acae0dccbd1cab7476ea8491a73a38a7c31e6912bf9f694a587c'),
}
def sha(raw):return hashlib.sha256(raw).hexdigest()
raws={}; pins={}
def read(path,wanted):
 raw=path.read_bytes();assert sha(raw)==wanted,str(path)
 pins[str(path)]={'sha256':wanted,'bytes':len(raw)}
 return raw
for name,(path,h) in paths.items():raws[name]=read(path,h)
j={name:json.loads(raws[name]) for name in paths if paths[name][0].suffix=='.json'}
d=j['declaration'];old=j['old_plan'];plan=j['held_plan'];gen=j['held_generation']['derivation'];ledger=j['initial_ledger'];prior=j['historical_final']
assert d['file_count']==15721 and d['physical_bytes'] is None
assert j['census']['file_count']==15721 and j['census']['physical_bytes']==1879160269
assert len(d['input_refs'])==15721 and len(old['source_inputs'])==892 and len(plan['source_inputs'])==898
assert all(plan['source_inputs'].get(p)==h for p,h in old['source_inputs'].items())
added={p:h for p,h in plan['source_inputs'].items() if p not in old['source_inputs']}
assert added==gen['added_explicit_source_pins'] and len(added)==6
outputs=gen['predicted_output_content']; assert set(outputs)=={'helper','plan','guard','outer'}
rows={}
for name,pin in outputs.items():
 raw=raws['held_'+name]
 assert sha(raw)==pin['sha256'] and len(raw)==pin['bytes']
 rows[pin['path']]={**pin,'role':'held future operational '+name,'placement_performed_or_absence_checked_here':False}
helper=outputs['helper']['path'];offline={p:h for p,h in added.items() if p!=helper}
assert len(offline)==5 and added[helper]==outputs['helper']['sha256']
for path,h in offline.items():
 raw=read(Path(path),h)
 rows[path]={'path':path,'sha256':h,'bytes':len(raw),'role':'repair provenance promoted to physical obligation by current898 source_inputs'}
assert len(rows)==9 and not(set(rows)&set(d['input_refs']))
four=sum(v['bytes'] for v in outputs.values());five=sum(rows[p]['bytes'] for p in offline)
assert (four,five,four+five)==(752630,240319,992949)
for name in ['MAT8','held_guard','held_outer','held_helper','builder02']:ast.parse(raws[name])
needles={'MAT8':"memory.map(root['checked_files']);memory.map(plan['source_inputs'])",'held_guard':"probe.map(plan['source_inputs'])",'held_outer':"for path,digest in v7plan['source_inputs'].items():snapshot.file(path,digest)"}
anchors=[]
for name,needle in needles.items():
 lines=raws[name].decode().splitlines(); matches=[i+1 for i,line in enumerate(lines) if needle in line]
 assert len(matches)==1
 anchors.append({'source':str(paths[name][0]),'sha256':paths[name][1],'line':matches[0],'text':lines[matches[0]-1]})
for name in ['MAT8','held_guard','held_outer','held_helper']:
 assert all(key not in raws[name].decode() for key in ['source_clearance_context','helper_manifest','helper_freeze','helper_peer'])
assert all(all(v==0 for v in row.values()) for row in j['context_review']['reader_literal_survey'].values())
def encoded(value):return (json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
assert encoded(plan)==raws['held_plan']
assert "json.dumps(value, sort_keys=True, indent=2, allow_nan=False)" in raws['builder02'].decode()
alternate=json.loads(raws['held_plan'])
for p in offline:del alternate['source_inputs'][p]
assert len(alternate['source_inputs'])==893 and all(alternate['source_inputs'].get(p)==h for p,h in old['source_inputs'].items())
forecast=encoded(alternate);delta=len(raws['held_plan'])-len(forecast);four893=four-delta
assert (len(forecast),delta,four893)==(167465,1102,751528)
account=ledger['provider_accounting'];assert account['SC_bytes_advisory']==j['census']['physical_bytes']
cap=account['unchanged_limit'];I=account['I_reserved_bytes'];W=account['W_reserved_bytes'];D=account['D_max_failed_whole_bytes'];ceiling=cap-I-W-D
assert (cap,I,W,D,ceiling)==(2147483648,16777216,50331648,132759064,1947615720)
historical=prior['conditional_writer_known_minimum_bytes'];residual=prior['conditional_remaining_before_unresolved_U_and_map_repetition']
assert historical==1946344439 and residual==1271281 and historical+residual==ceiling
sc=j['census']['physical_bytes'];Hprev=account['H_source_forecast_bytes'];assert Hprev==142293
actual=j['actual_v11_preservation']
assert actual['observed_input_count']==15721 and actual['observed_input_bytes']==sc
assert actual['actual_exit_code']==1 and actual['observed_second_pass_and_final_identity_count']==0
actual_files={Path(p).name:pin for p,pin in actual['artifacts'].items() if '/persistent-string-promotion-boundary-preparation-v11/' in p}
assert actual_files['input-inventory.json']['bytes']==16012838
assert actual_files['first-pass.jsonl']['bytes']==16337399
assert actual_files['checked-input-refs.json']['bytes']==actual_files['declared-input-refs.json']['bytes']==2885231
scenarios=[]
for name,count,increment in [('held898_current_reader_obligations',9,four+five),('selected893_conditional_source_shape',4,four893)]:
 floor=sc+increment
 scenarios.append({'scenario':name,'known_new_path_count':count,'known_new_source_component_bytes':increment,
  'retained_plus_source_component_count':15721+count,'retained_plus_source_component_bytes':floor,
  'provider_physical_remaining_before_H_and_other_new_physical_inputs':ceiling-floor,
  'unchanged_old_H_shape_sensitivity_only':{'H_bytes':Hprev,'provider_remaining':ceiling-floor-Hprev},
  'historical_final_residual_sensitivity_only':{'old_residual':residual,'oldSC_v10_to_v11_increment':48800,'raw_new_source_component':increment,'arithmetic_difference':residual-48800-increment,
   'not_a_new_route_lower_bound_or_feasibility_result':True}})
report={
 'schema':'promotion_v13_g7_coherent_route_finite_phase_analysis_v1','checked_source_metadata':pins,
 'held898_rows':rows,'held898_plan_new_inputs':added,'five_optional_new_design_provenance_leaves':offline,
 'retained_SC_premise':{'declaration':str(paths['declaration'][0]),'advisory_census':str(paths['census'][0]),'count':15721,'bytes':sc,'payloads_reread_or_statted_here':False,'new_paths_disjoint_by_exact_metadata_membership':True},
 'reader_authority_anchors':anchors,
 'actual_v11_failure_metadata_from_root_preservation':{'authority':str(paths['actual_v11_preservation'][0]),'capture_files_not_reread_here':True,'actual_exit_code':1,'observed_first_pass_count':15721,'observed_first_pass_bytes':sc,'observed_second_pass_and_final_identity_count':0,'artifact_metadata':actual_files,'advisory_inventory_forecast_bytes':16012834,'actual_inventory_bytes':16012838,'advisory_first_journal_forecast_bytes':16337395,'actual_first_journal_bytes':16337399,'both_actual_lengths_exceed_advisory_forecast_by':4,'no_success_H_result_or_second_journal_in_this_failure':'No successful artifact sizes are inferred from failure outputs; new-route widths must be reobserved or conservatively bounded.'},
 'current898_five_leaves_are_mandatory':True,
 'alternate893_conditions':['Preserve every original892 source pin and every original15721 physical obligation.','A new immutable plan may leave five repair provenance leaves in descriptive context/offline review only; direct runtime selection then adds only the operational helper.','Derived plan/outer/guard hashes and independent/root clearances must be regenerated; existing898 source bytes cannot be silently reinterpreted.','Future combined runtime checked_files must still include every concrete reader requirement, and must not implicitly reintroduce offline-only repair artifacts.','Finite literal/key survey is not a proof of exhaustive future dispatch closure.'],
 'conditional893_serialization':{'actual_new_output_generated_here':False,'only_changed_plan_field':'source_inputs: delete exactly the five new provenance pairs','all_other_plan_values_retained':True,'old_plan_bytes':168567,'forecast_plan_bytes':len(forecast),'forecast_plan_sha256':sha(forecast),'map_encoding_reduction':delta,'outer_guard_helper_length_conservation_required':True,'forecast_four_source_bytes':four893,'conditional_total_saving_vs898':five+delta},
 'unchanged_provider_caps':{'total':cap,'I':I,'W':W,'D':D,'necessary_physical_ceiling':ceiling,'count_limit':16384,'leaf_limit':268435456},
 'scenarios':scenarios,
 'required_unresolved_components':['Fresh combined source root and peer records plus every actually required checked-map member.','Retargeted MAT source and its source clearances; oldMAT8 is62250B and selected by old fixed_static_anchor/materializer maps, but no ungenerated successor size is invented.','Any new selection/control sources and clearances required by the concrete future selected shallow maps.','Future exact binding,H,inventory,first/second journal,pinmap,result,actual acceptance/terminal controls and later absence/boundary/writer controls.','K(U), R(U union K) bytes, including all additional path/hash map repetition under actual selected serializer/schema.'],
 'historical_final_scope':'The old1,946,344,439B known-U/K/R lower bound uses v10 successful-output path/width/serializer premises. Residual sensitivity numbers are arithmetic illustrations only; they are not transferable final-route lower bounds.',
 'initial_vs_final_scope':'Initial preparation adds H to the selected SC and does not require K/R or finalU. Final writer requires complete U/K/R. A positive initial raw margin does not admit either phase or bound Python heap/RSS.',
 'future_counts_bytes_widths_sessions_or_resources_fabricated':False,'actual_jobs_run':False,'payload_reads_or_stats':False,'selected_source_imports_or_execution':False,
 'initial_stage_admitted':False,'final_phase_admitted':False,'feasibility_proved':False,'impossibility_proved':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'analysis-v1.json').open('xb') as f:f.write(raw)
print(json.dumps({'analysis_sha256':sha(raw),'analysis_bytes':len(raw),'metadata_pin_count':len(pins),'scenarios':scenarios,'forecast893_plan_bytes':len(forecast),'forecast893_plan_sha256':sha(forecast),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
