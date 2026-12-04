#!/usr/bin/env python3
"""Read-only metadata recipe; does not run compiler or HOL commands."""
import hashlib
import json
import math
from pathlib import Path
import sys

REPO = Path(__file__).resolve().parents[4]
CLOUD = REPO / 'verification/cloud'
sys.path.insert(0, str(CLOUD))
import rebuild_hol_relational11 as recipe

sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
catalog, units, sources, expected, provenance = recipe.source_contract(CLOUD)
proof = Path('/workspace/.proof-native')
prefix = proof / 'opam/conleche-linux'
core = proof / 'hol-linux-core-build-v3'
foundation = proof / 'hol-linux-foundation-v1'
checker = proof / 'hol-linux-checker5-v1'
base32 = proof / 'hol-linux-base32-v1'
base64 = proof / 'hol-linux-base64-v1'
build = proof / 'hol-linux-relational11-v1'
evidence = proof / 'hol-linux-relational11-evidence-v1'
core_result = json.loads((core/'bootstrap-result.json').read_text())
commands = recipe.relational11_recipe(prefix, core, foundation, checker, base32, base64, build, core_result, catalog, units)
selection = json.loads((REPO/'verification/logs/hol-native-relational11-selection-v1.json').read_text())
records = {r['unit']: r for r in selection['records']}
timings = []
for stage, base in [('checker5', checker), ('base32', base32), ('base64', base64)]:
    result_path = base / (stage+'-result.json')
    result = json.loads(result_path.read_text())
    entry = result['commands'][-1]
    receipt_path = Path(entry['attempt'])/'receipt.json'
    if sha(receipt_path) != entry['receipt_sha256']:
        raise ValueError('changed timing receipt')
    receipt = json.loads(receipt_path.read_text())
    if receipt['status'] != 'command_passed_not_proof_accepted' or receipt['exit_code'] != 0:
        raise ValueError('unsuccessful timing receipt')
    timings.append({'stage':stage,'result':str(result_path),'result_sha256':sha(result_path),
        'receipt':str(receipt_path),'receipt_sha256':sha(receipt_path),
        'elapsed_seconds':receipt['elapsed_seconds'], 'sampled_peak_group_rss_bytes':receipt['sampled_peak_group_rss_bytes']})
per_unit = max((timings[1]['elapsed_seconds']-timings[0]['elapsed_seconds'])/32,
               (timings[2]['elapsed_seconds']-timings[1]['elapsed_seconds'])/64)
estimate = timings[-1]['elapsed_seconds'] + 11*per_unit
rounded_double = math.ceil(2*estimate/60)*60
assert commands[-1]['seconds'] == max(480, rounded_double)
argv = ['python3',str(CLOUD/'rebuild_hol_relational11.py')]
for flag, value in [('prefix',prefix),('core-build',core),('foundation-build',foundation),('checker5-build',checker),
                    ('base32-build',base32),('base64-build',base64),('build-dir',build),('evidence',evidence)]:
    argv += ['--'+flag, str(value)]
argv += ['--execute']
plan = {
 'status':'source_only_relational11_candidate_not_executed','full_port_complete':False,'proof_acceptance':False,
 'historical_sequence': {'old_registry_before':185,'old_registry_after':199,'claims_fresh_registry_identity':False,
                        'next_cohort_after_relational11':'table21','fresh_project_prefix_before':118,'fresh_project_prefix_if_passed':129},
 'base64_result_sha256':recipe.BASE64_RESULT_SHA,'base64_ledger_sha256':recipe.BASE64_LEDGER_SHA,
 'source_units':[{'unit':u,'source':'hol-light/'+u.lower()+'.ml','sha256':records[u]['source_sha256'],
                  'source_open_dependencies':records[u]['source_open_dependencies'],
                  'historical_required_initializers':records[u]['descriptor']['required_initializers']} for u in units],
 'expected_exports':len(expected),'historical_export_ledger_sha256':recipe.LEDGER_SHA,
 'pinned_historical_inputs':{str(p.relative_to(REPO)):sha(p) for p in provenance},
 'new_driver_and_helpers':{str(p.relative_to(REPO)):sha(p) for p in [CLOUD/'rebuild_hol_relational11.py',CLOUD/'review_hol_base64.py',CLOUD/'relational11_prestate.ml',CLOUD/'relational11_ledger.ml',CLOUD/'test_hol_relational11.py']},
 'namespace': {'historical_mathematical_argv_recovered':False,'fresh_fixed_opens':['Hol_loader','Hol_fast'],
   'source_explicit_opens_preserved':True,'source_text_changed':False,'historical_interface_dependency_count_range':[1220,1230],
   'historical_interface_boundary':'verification/logs/hol-native-relational11-interface-boundary-v1.json',
   'historical_interface_boundary_sha256':sha(REPO/'verification/logs/hol-native-relational11-interface-boundary-v1.json'),
   'scope':'Exact historical proof source bytes and export contract, freshly compiled in an explicitly reconstructed namespace. No claim of original compiler argv or old CMI/CMO identity.'},
 'execution_contract':{'command_count':len(commands),'compile_count':14,'linked_new_mathematical_units':11,'linked_extra_support_units':0,
   'same_process_complete_prior_prefix_replay':True,'exact_prior_export_and_state_ledger_comparison':True,
   'new_exports_require_empty_hypotheses_and_term_free_variables':True,'ordered_axioms_and_basic_rewrites_unchanged':True,
   'old_definition_tail_and_type_constant_entries_preserved':True,'new_definition_count_measured_at_runtime':True,
   'rss_cap_bytes':1024**3,'effective_memory_reserve_bytes':7*1024**3,'compile_link_timeout_seconds':90,
   'objinfo_timeout_seconds':30,'runtime_timeout_seconds':480},
 'timing_rationale':{'actual_timings':timings,'maximum_observed_seconds_per_added_unit':per_unit,
   'estimated_cumulative_seconds_for_11_additional_units':estimate,'double_estimate_rounded_up_to_minute_seconds':rounded_double,
   'retained_predecessor_runtime_budget_seconds':480,
   'rationale':'Keep the existing finite 480-second replay cap. It exceeds twice the measured-prefix extrapolation, rounded up to a minute. The new slice is unmeasured, theorem costs are nonuniform, and this estimate is not a completion guarantee; timeout remains failure and requires separately reviewed evidence before any retry.'},
 'launch_argv':argv,'recipe':commands,
 'scope':'Only source preparation; root must schedule any actual run after independent review. No stage2, registry446, or full-port acceptance.'}
out = CLOUD/'relational11-linux-plan-v1.json'
with out.open('x') as stream:
    json.dump(plan,stream,indent=2);stream.write('\n')
print(json.dumps({'plan':str(out),'sha256':sha(out),'commands':len(commands),'new_sources':len(units),'exports':len(expected),'runtime_cap':480}))
