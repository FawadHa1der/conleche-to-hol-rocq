#!/usr/bin/env python3
"""Append the observed MAT9 source identity; leave its reviews unresolved."""
from pathlib import Path
import hashlib,json
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';O=E/'persistent-string-promotion-v13-d12-selection-plan-source-v1'
pins={}
def sha(raw):return hashlib.sha256(raw).hexdigest()
def read(path,h):
 raw=path.read_bytes();assert sha(raw)==h,str(path)
 pins[str(path)]={'sha256':h,'bytes':len(raw)};return raw
plan=json.loads(read(O/'selection-plan-v1.json','3a0c291d4c74d3da0ca4db636634cfafca967ee91d3a23f6f7de6e57d21c799b'))
generation_path=E/'persistent-string-promotion-v13-g7-mat9-root-v1/generation.json'
gen=json.loads(read(generation_path,'5c459d6652ec3cf65eec16f7963643651f06a7ab7e56393821c71526e320a32e'))
source=gen['actual_output'];assert source=={'path':str(E/'persistent-string-promotion-boundary-builder-source-v9/materialize_boundary.py'),'sha256':'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c','bytes':62250}
raw=read(Path(source['path']),source['sha256']);assert len(raw)==62250
assert gen['actual_source_files_written']==1 and gen['canonical_MAT9_source_clearance_issued'] is False
decl=json.loads(read(E/'persistent-string-promotion-boundary-selection-v11-draft/source-resolution-observation-v1/declaration.json','3b38cf56142243822c0c69c8bcf7fc1a60e842eaa32f983c32b208f4d22e8447'))
assert source['path'] not in decl['input_refs'] and source['path'] not in plan['known_new_runtime_source_records']
known_bytes=plan['known_new_runtime_record_bytes']+len(raw);assert known_bytes==1084993
report={
 'schema':'promotion_v13_D12_observed_MAT9_source_addendum_v1','checked_source_metadata':pins,
 'base_plan':{'path':str(O/'selection-plan-v1.json'),'sha256':sha((O/'selection-plan-v1.json').read_bytes())},
 'base_plan_preserved_unchanged':True,'only_resolved_plan_parameter':'active_role_parameters.materializer',
 'materializer':{'path':source['path'],'sha256':source['sha256']},'materializer_bytes':62250,
 'materializer_root':None,'materializer_peer':None,'MAT9_source_review_map_counts':None,
 'source_placement_metadata':{'path':str(generation_path),'sha256':pins[str(generation_path)]['sha256']},
 'canonical_MAT9_source_clearance_accepted_here':False,
 'known_new_runtime_source_records_count':7,'known_new_runtime_source_records_bytes':known_bytes,
 'known_component_bytes_disjoint_from_old15721':True,
 'actual_new_selection_count':None,'actual_new_selection_bytes':None,
 'source_generation_gate':'The six current semantic roles still require actual MAT9 source root/peer records and exact reviewed map counts. A source placement alone cannot resolve or authorize those records.',
 'planner48_map16_pending6_recipe_unchanged':True,'binding_current_role_chronology_contract_unchanged':True,
 'D12_sources_or_configuration_emitted':False,'payload_scan_or_stat_performed':False,
 'selected_source_imported_or_executed':False,'canonical_source_written_here':False,
 'execution_authorization':False,'runtime_admission':False,'initial_stage_admitted':False,'final_phase_admitted':False,
 'proof_acceptance':False,'full_port_complete':False,
}
out=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
with (O/'actual-MAT9-source-addendum-v1.json').open('xb') as f:f.write(out)
print(json.dumps({'addendum_sha256':sha(out),'addendum_bytes':len(out),'known_new_record_count':7,'known_new_record_bytes':known_bytes,'MAT9_root':None,'MAT9_peer':None,'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
