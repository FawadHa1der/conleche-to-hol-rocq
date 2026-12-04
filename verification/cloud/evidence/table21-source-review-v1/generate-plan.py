#!/usr/bin/env python3
"""Metadata-only source/recipe preparation; never invokes proof tools."""
import hashlib
import json
import math
from pathlib import Path
import sys

REPO=Path(__file__).resolve().parents[4]
CLOUD=REPO/'verification/cloud'
sys.path.insert(0,str(CLOUD))
import rebuild_hol_table21 as table
sha=lambda path:hashlib.sha256(Path(path).read_bytes()).hexdigest()
catalog,prior_units,units,sources,expected,provenance,scopes=table.source_contract(CLOUD)
proof=Path('/workspace/.proof-native')
prefix=proof/'opam/conleche-linux'
core=proof/'hol-linux-core-build-v3'
foundation=proof/'hol-linux-foundation-v1'
checker=proof/'hol-linux-checker5-v1'
base32=proof/'hol-linux-base32-v1'
base64=proof/'hol-linux-base64-v1'
prior=proof/'hol-linux-relational11-v1'
build=proof/'hol-linux-table21-v1'
evidence=proof/'hol-linux-table21-evidence-v1'
core_result=json.loads((core/'bootstrap-result.json').read_text())
commands=table.table21_recipe(prefix,core,foundation,checker,base32,base64,prior,build,core_result,catalog,prior_units,units,scopes)
selection=json.loads((REPO/'verification/logs/hol-native-table21-selection-v1.json').read_text())
records={row['unit']:row for row in selection['records']}
timings=[]
for stage,base in [('checker5',checker),('base32',base32),('base64',base64),('relational11',prior)]:
    result_path=base/(stage+'-result.json')
    result=json.loads(result_path.read_text())
    entry=result['commands'][-1]
    receipt_path=Path(entry['attempt'])/'receipt.json'
    if sha(receipt_path)!=entry['receipt_sha256']:raise ValueError('changed timing receipt')
    receipt=json.loads(receipt_path.read_text())
    if receipt['status']!='command_passed_not_proof_accepted' or receipt['exit_code']!=0:raise ValueError('unsuccessful timing receipt')
    timings.append({'stage':stage,'result':str(result_path),'result_sha256':sha(result_path),
      'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path),'elapsed_seconds':receipt['elapsed_seconds'],
      'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes']})
per_unit=max((timings[i+1]['elapsed_seconds']-timings[i]['elapsed_seconds'])/count for i,count in enumerate([32,64,11]))
estimate=timings[-1]['elapsed_seconds']+21*per_unit
rounded_double=math.ceil(2*estimate/60)*60
assert commands[-1]['seconds']==max(480,rounded_double)
argv=['python3',str(CLOUD/'rebuild_hol_table21.py')]
for flag,value in [('prefix',prefix),('core-build',core),('foundation-build',foundation),('checker5-build',checker),
                   ('base32-build',base32),('base64-build',base64),('relational11-build',prior),('build-dir',build),('evidence',evidence)]:
    argv+=['--'+flag,str(value)]
argv+=['--execute']
plan={'status':'source_only_table21_candidate_not_executed','full_port_complete':False,'proof_acceptance':False,
'historical_sequence':{'old_registry_before':199,'old_registry_after':223,'claims_fresh_registry_identity':False,
'next_cohort_after_table21':'checked_parts56','fresh_project_prefix_before':129,'fresh_project_prefix_if_passed':150},
'relational11_result_sha256':table.RELATIONAL11_RESULT_SHA,'relational11_ledger_sha256':table.RELATIONAL11_LEDGER_SHA,
'source_units':[{'unit':u,'source':'hol-light/'+u.lower()+'.ml','sha256':records[u]['source_sha256'],
'source_open_dependencies':records[u]['source_open_dependencies'],'historical_required_initializers':records[u]['descriptor']['required_initializers'],
'fresh_compiler_opens':scopes[u],'catalog_index':catalog['load_order'].index(u) if u in catalog['load_order'] else None,
'namespace_basis':'available original frontend opens in original order' if i<18 else 'recorded ordered compiler opens'} for i,u in enumerate(units)],
'expected_exports':len(expected),'historical_export_ledger_sha256':table.LEDGER_SHA,
'pinned_historical_inputs':{str(p.relative_to(REPO)):sha(p) for p in provenance},
'new_driver_and_helpers':{str(p.relative_to(REPO)):sha(p) for p in [CLOUD/'rebuild_hol_table21.py',CLOUD/'review_hol_relational11.py',CLOUD/'table21_prestate.ml',CLOUD/'table21_ledger.ml',CLOUD/'test_hol_table21.py']},
'namespace':{'historical_mathematical_argv_identity_claimed':False,'first_18_scopes':'Reconstructed by filtering the original ordered frontend opens to available accepted modules or earlier selected table21 sources. Missing unselected interfaces are omitted; source-level opens and all source bytes are unchanged.',
'last_3_scopes':'Field-laws uses the seven ordered opens recorded in the pinned selection; graded-transfer and type-laws use Hol_loader/Hol_fast, extracted from their pinned fresh_compilations command receipts.',
'extra_support_sources_compiled':0,'extra_support_objects_linked':0,
'limitation':'Recorded runtime dependencies do not establish full historical interface closure. This new fresh compile may reveal unresolved compile-time requirements; any failure must be preserved and reviewed before a separate retry.'},
'execution_contract':{'command_count':len(commands),'compile_count':24,'linked_new_mathematical_units':21,
'same_process_complete_prior_prefix_replay':True,'exact_prior_export_and_state_ledger_comparison':True,
'new_exports_require_empty_hypotheses_and_term_free_variables':True,'ordered_axioms_and_basic_rewrites_unchanged':True,
'old_definition_tail_and_type_constant_entries_preserved':True,'new_definition_count_measured_at_runtime':True,
'rss_cap_bytes':1024**3,'effective_memory_reserve_bytes':7*1024**3,'compile_link_timeout_seconds':90,'objinfo_timeout_seconds':30,'runtime_timeout_seconds':480},
'timing_rationale':{'actual_timings':timings,'maximum_observed_seconds_per_added_unit':per_unit,
'estimated_cumulative_seconds_for_21_additional_units':estimate,'double_estimate_rounded_up_to_minute_seconds':rounded_double,
'retained_predecessor_runtime_budget_seconds':480,
'rationale':'Keep the finite 480-second cumulative runtime cap, equal to the larger of the existing cap and twice the worst observed per-module extrapolation rounded up to a minute. Table21 is unmeasured; theorem costs are nonuniform and historical whole-cohort times are not slice bounds. Timeout remains a failed attempt requiring preserved evidence and separately reviewed retry.'},
'launch_argv':argv,'recipe':commands,
'scope':'Source preparation only. Root schedules actual jobs after independent review; no registry446, stage2, or full-port acceptance.'}
output=CLOUD/'table21-linux-plan-v1.json'
with output.open('x') as stream:json.dump(plan,stream,indent=2);stream.write('\n')
print(json.dumps({'plan':str(output),'sha256':sha(output),'commands':len(commands),'new_sources':len(units),'exports':len(expected),'runtime_cap':480,'estimated_seconds':estimate}))
