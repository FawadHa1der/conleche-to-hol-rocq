#!/usr/bin/env python3
"""Reconstruct continuation metadata only; no compiler, kernel, or proof runner."""
import hashlib
import json
from pathlib import Path

REPO=Path(__file__).resolve().parents[4]
CLOUD=REPO/'verification/cloud'
LOGS=REPO/'verification/logs'
sha=lambda path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
read=lambda path:json.loads(Path(path).read_text())
inputs={}
def load(path, expected=None):
    digest=sha(path)
    if expected is not None and digest!=expected:raise ValueError('changed pinned input: '+str(path))
    inputs[str(path.relative_to(REPO))]=digest
    return read(path)

catalog=load(LOGS/'hol-native-base774-feasibility-v1.json','dcc72fa0eab8fa7729fec89445d05416e90ccf4268fe0b417e062e205e1f243c')
exports=load(CLOUD/'hol-baseline-export-catalog-v1.json')
project=load(CLOUD/'hol-project-reconstruction-manifest-v1.json','c56e1db0932ab95f0dc6f937d3f2a1284c9c5a53c7b3b6164b60c16917028ff0')
source_rows={row['unit']:row for row in project['sources']}
cohort_rows={row['cohort']:row for row in exports['cohorts']}
accepted=set(catalog['load_order'][:118])
for stage in ['relational11','table21','checked-parts56']:
    selected=load(LOGS/('hol-native-'+stage+'-selection-v1.json'))
    accepted.update(selected['topological_order'])
assert len(accepted)==206
available=accepted|set(project['toolchain_and_core_units'])
stages=[('checked_parts4','08c58752dadb868e3de4f8f4478ad638268d713245ae448a275934f785c3d095',282,289),
('static32','55c2a3af8d0bd62476754df3a44c3ec7e06f855531372b4407d1a72647135601',289,324),
('static_next32','7fbec6d5dbab3b1e4f2c905b41f965ddba4c91db3d30820ce2bd1675ec1c8da4',324,359),
('static_third32','d06a39557d78dbc52b450f1513319cda564778fc8835050f2a822c772f693710',359,394),
('static_fourth32','91ed03e893c55fccb1fc45a1aa0df3557726051d03a98671ba3c43681b2c9515',394,429),
('promise_protocol',None,None,None),('promise_force',None,None,None),('promise_force_cache',None,None,None),
('dynamic_restore_stage1',None,None,None)]
proposal=load(LOGS/'hol-native-checked-parts3-source-build-proposal-v1.json','8060ddeb77e075a44a16e2dde7fc6a7332606d90185ad97d09110f0db8dbecae')
compile_receipt=load(LOGS/'hol-native-checked-parts3-source-build-attempt2-checkpoint.json','67d6a42d43c5c5709c3d26768ef2b786ac32a63df2b2345f93085af5f1e5ecea')
projection_receipt=load(LOGS/'hol-projection-checked-parts-checkpoint.json','8f091b0e5e292aa240f2c154921f690e9d081abb887ae1ac0778d73045643ff3')
known_scopes={}
for row in proposal['new_sources']:
    command=row['command']
    if command not in [item['command'] for item in compile_receipt['commands']]:raise ValueError('proposal/receipt command mismatch')
    known_scopes[row['unit']]=[command[i+1] for i,item in enumerate(command) if item=='-open']
for row in projection_receipt['fresh_compilations']:
    command=row['command'];known_scopes[row['unit']]=[command[i+1] for i,item in enumerate(command) if item=='-open']
assert len(known_scopes)==4
cohorts=[]
count=206
for stage,pin,old_before,old_after in stages:
    contract=cohort_rows[stage]
    ledger_path=REPO/contract['source_ledger']
    ledger=load(ledger_path,contract['source_ledger_sha256'])
    selection=None
    if pin:
        selection=load(LOGS/('hol-native-'+stage.replace('_','-')+'-selection-v1.json'),pin)
        order=selection['topological_order']
        selected_rows={row['unit']:row for row in selection['records']}
        assert set(order)==set(contract['project_units'])
    else:
        order=contract['project_units'];selected_rows={}
    source_details=[]
    for unit in order:
        row=source_rows[unit]
        path=REPO/row['source']
        if sha(path)!=row['sha256']:raise ValueError('source mismatch: '+unit)
        selected=selected_rows.get(unit,{})
        if selected and selected['source_sha256']!=row['sha256']:raise ValueError('selection/manifest source mismatch')
        descriptor=selected.get('descriptor',row['historical_runtime_descriptor'])
        dependencies=descriptor['required_initializers']
        open_dependencies=selected.get('source_open_dependencies',[])
        missing=[name for name in set(dependencies+open_dependencies) if name not in available and not name.startswith('Stdlib')]
        if missing:raise ValueError('dependency outside selected replay order: '+unit+str(missing))
        detail={'unit':unit,'source':row['source'],'source_sha256':row['sha256'],'compiled_filename':unit.lower()+'.ml',
          'runtime_dependencies':dependencies,'source_open_dependencies':open_dependencies,
          'catalog_index':catalog['load_order'].index(unit) if unit in catalog['load_order'] else None,
          'all_recorded_dependencies_available_in_order':True}
        if stage=='checked_parts4':
            detail['recorded_compiler_opens']=known_scopes[unit]
            assert set(known_scopes[unit])<=available
            receipt_name=selected.get('original_source_and_old_object_receipt',selected.get('original_receipt'))
            receipt_hash=selected.get('original_source_and_old_object_receipt_sha256',selected.get('original_receipt_sha256'))
            receipt_path=LOGS/Path(receipt_name).name
            load(receipt_path,receipt_hash)
            detail['source_proof_receipt']=str(receipt_path.relative_to(REPO))
            detail['source_proof_receipt_sha256']=receipt_hash
        source_details.append(detail);available.add(unit)
    before=count;count+=len(order)
    assert len(ledger)==contract['expected_export_count']
    cohorts.append({'cohort':stage,'historical_registry_before':old_before,'historical_registry_after':old_after,
      'fresh_mathematical_prefix_before_if_all_predecessors_pass':before,'fresh_mathematical_prefix_after_if_passed':count,
      'selection_sha256':pin,'source_unit_count':len(order),'expected_export_count':len(ledger),
      'expected_export_ledger':str(ledger_path.relative_to(REPO)),'expected_export_ledger_sha256':sha(ledger_path),
      'sources_in_replay_order':source_details,'proof_accepted':False})
assert count==342
assert sum(row['source_unit_count'] for row in cohorts)==136
assert sum(row['expected_export_count'] for row in cohorts)==662
map_data={'status':'source_only_continuation_map_not_executed','full_port_complete':False,'proof_acceptance':False,
'actual_project_prefix_at_preparation':150,'prospective_prefix_after_checked_parts56':206,
'checked_parts56_actual_result_sha256':None,'checked_parts56_actual_ledger_sha256':None,
'checked_parts56_acceptance_required_before_next_driver_anchor':True,'next_executable_driver_prepared':False,
'next_cohort':'checked_parts4','next_expected_exports':9,'next_project_units':4,
'next_recipe_expected_command_count':10,
'next_scope_evidence':'First three ordered compiler-open lists agree between historical native rebuild proposal and successful compile receipt; fourth comes from original successful fresh_compilations receipt. Source bytes are unchanged; old object/interface identity is not claimed for new Linux builds.',
'next_runtime_budget':'Not selected. Reassess from actual accepted checked_parts56 runtime and preserve reviewed finite bounds before launch.',
'cohorts':cohorts,'remaining_mathematical_source_count':136,'remaining_expected_export_count':662,
'final_historical_baseline_mathematical_source_count':342,'input_pins':inputs,
'boundary':'This maps exact historical source/export contracts only. Required runtime receipt, state/export acceptance and final correspondence audits remain separate. Reconstructing342 mathematical units does not itself establish historical446 registry identity or complete stage2, dynamic six-slot callbacks/knot, GraphRecKit, unrestricted inductive/declaration-fold, native/x64 or full-port obligations.'}
output=CLOUD/'hol-after-206-continuation-map-v1.json'
with output.open('x') as stream:json.dump(map_data,stream,indent=2);stream.write('\n')
print(json.dumps({'map':str(output),'sha256':sha(output),'next':'checked_parts4','cohorts':len(cohorts),'remaining_sources':136,'remaining_expected_exports':662,'actual_proof_jobs':0}))
