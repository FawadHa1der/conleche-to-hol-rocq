#!/usr/bin/env python3
"""Metadata-only preparation of checked_parts56; no proof-tool invocation."""
import hashlib
import json
import math
from pathlib import Path
import sys

REPO=Path(__file__).resolve().parents[4]
CLOUD=REPO/'verification/cloud'
sys.path.insert(0,str(CLOUD))
import rebuild_hol_checked_parts56 as checked
sha=lambda path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
catalog,rel_units,prior_units,prior_scopes,units,sources,expected,provenance,scopes=checked.source_contract(CLOUD)
proof=Path('/workspace/.proof-native')
prefix=proof/'opam/conleche-linux'
core=proof/'hol-linux-core-build-v3'
foundation=proof/'hol-linux-foundation-v1'
checker=proof/'hol-linux-checker5-v1'
base32=proof/'hol-linux-base32-v1'
base64=proof/'hol-linux-base64-v1'
relational11=proof/'hol-linux-relational11-v1'
prior=proof/'hol-linux-table21-v1'
build=proof/'hol-linux-checked-parts56-v1'
evidence=proof/'hol-linux-checked-parts56-evidence-v1'
core_result=json.loads((core/'bootstrap-result.json').read_text())
commands=checked.checked_parts56_recipe(prefix,core,foundation,checker,base32,base64,relational11,prior,build,
    core_result,catalog,rel_units,prior_units,prior_scopes,units,scopes)
selection=json.loads((REPO/'verification/logs/hol-native-checked-parts56-selection-v1.json').read_text())
records={row['unit']:row for row in selection['records']}
timings=[]
for stage,base in [('checker5',checker),('base32',base32),('base64',base64),('relational11',relational11),('table21',prior)]:
    result_path=base/(stage+'-result.json');result=json.loads(result_path.read_text());entry=result['commands'][-1]
    receipt_path=Path(entry['attempt'])/'receipt.json'
    if sha(receipt_path)!=entry['receipt_sha256']:raise ValueError('changed timing receipt')
    receipt=json.loads(receipt_path.read_text())
    if receipt['status']!='command_passed_not_proof_accepted' or receipt['exit_code']!=0:raise ValueError('unsuccessful timing receipt')
    timings.append({'stage':stage,'result':str(result_path),'result_sha256':sha(result_path),
      'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path),'elapsed_seconds':receipt['elapsed_seconds'],
      'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes']})
per_unit=max((timings[i+1]['elapsed_seconds']-timings[i]['elapsed_seconds'])/count for i,count in enumerate([32,64,11,21]))
estimate=timings[-1]['elapsed_seconds']+56*per_unit
rounded_double=math.ceil(2*estimate/60)*60
assert commands[-1]['seconds']==max(480,rounded_double)==600
argv=['python3',str(CLOUD/'rebuild_hol_checked_parts56.py')]
for flag,value in [('prefix',prefix),('core-build',core),('foundation-build',foundation),('checker5-build',checker),
    ('base32-build',base32),('base64-build',base64),('relational11-build',relational11),('table21-build',prior),
    ('build-dir',build),('evidence',evidence)]:argv+=['--'+flag,str(value)]
argv+=['--execute']
plan={'status':'source_only_checked_parts56_candidate_not_executed','full_port_complete':False,'proof_acceptance':False,
'historical_sequence':{'old_registry_before':223,'historical_proof_only_units':279,'historical_with_three_controls_units':282,
'claims_fresh_registry_identity':False,'fresh_project_prefix_before':150,'fresh_project_prefix_if_passed':206},
'table21_result_sha256':checked.TABLE21_RESULT_SHA,'table21_ledger_sha256':checked.TABLE21_LEDGER_SHA,
'source_units':[{'unit':unit,'source':'hol-light/'+unit.lower()+'.ml','sha256':records[unit]['source_sha256'],
'source_open_dependencies':records[unit]['source_open_dependencies'],'historical_required_initializers':records[unit]['descriptor']['required_initializers'],
'fresh_compiler_opens':scopes[unit],'catalog_index':catalog['load_order'].index(unit)} for unit in units],
'expected_exports':len(expected),'historical_export_ledger_sha256':checked.LEDGER_SHA,
'pinned_historical_inputs':{str(path.relative_to(REPO)):sha(path) for path in provenance},
'new_driver_and_helpers':{str(path.relative_to(REPO)):sha(path) for path in [CLOUD/'rebuild_hol_checked_parts56.py',CLOUD/'review_hol_table21.py',CLOUD/'checked_parts56_prestate.ml',CLOUD/'checked_parts56_ledger.ml',CLOUD/'test_hol_checked_parts56.py']},
'namespace':{'historical_mathematical_argv_identity_claimed':False,
'fresh_scopes':'Original ordered frontend opens filtered to available accepted modules or earlier selected sources. Unselected interfaces omitted; source-level opens and exact source text unchanged.',
'extra_support_sources_compiled':0,'extra_support_objects_linked':0,
'limitation':'Recorded source/runtime dependencies do not establish full historical interface closure. An unresolved compile-time requirement is failure, preserved before any separately reviewed retry.'},
'execution_contract':{'command_count':len(commands),'compile_count':59,'linked_new_mathematical_units':56,
'same_process_complete_prior_prefix_replay':True,'exact_prior_export_and_state_ledger_comparison':True,
'new_exports_require_empty_hypotheses_and_term_free_variables':True,'ordered_axioms_and_basic_rewrites_unchanged':True,
'old_definition_tail_and_type_constant_entries_preserved':True,'new_definition_count_measured_at_runtime':True,
'rss_cap_bytes':1024**3,'effective_memory_reserve_bytes':7*1024**3,'compile_link_timeout_seconds':90,'objinfo_timeout_seconds':30,'runtime_timeout_seconds':600},
'timing_rationale':{'actual_timings':timings,'maximum_observed_seconds_per_added_unit':per_unit,
'estimated_cumulative_seconds_for_56_additional_units':estimate,'double_estimate_rounded_up_to_minute_seconds':rounded_double,
'previous_runtime_budget_seconds':480,'new_runtime_budget_seconds':600,
'rationale':'Set a finite 600-second cumulative replay cap before execution, doubling the worst observed per-module extrapolation and rounding up to a minute. This expands only the runtime budget for the larger cohort. The new slice is unmeasured and theorem costs are nonuniform; the estimate is not a completion guarantee. Any timeout remains a failed attempt requiring preserved evidence and separately reviewed retry.'},
'launch_argv':argv,'recipe':commands,
'scope':'Source preparation only; root schedules all actual runs after independent review. No registry446, stage2, or full-port acceptance.'}
output=CLOUD/'checked-parts56-linux-plan-v1.json'
with output.open('x') as stream:json.dump(plan,stream,indent=2);stream.write('\n')
print(json.dumps({'plan':str(output),'sha256':sha(output),'commands':len(commands),'new_sources':len(units),'exports':len(expected),'runtime_cap':600,'estimated_seconds':estimate}))
