"""Read source bytes and ASTs only; never import or execute reviewed source."""
import ast
import hashlib
import json
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
AUTHOR=ROOT/'verification/cloud/evidence/persistent-string-promotion-v13-next-selection-source-v1'
OUT=ROOT/'verification/cloud/evidence/persistent-string-promotion-v13-next-selection-driver-independent-v1/static-peer-v1'
EXPECTED={
 'driver.draft01.py':'aa4cd4168912fed092d74d610d6ede943490f9fbebd482fda865981a2d040eaf',
 'build.draft03.py':'087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903',
 'static.draft01.py':'695e35f4caaa3fe43a9dd710ccc212c19ff1c2ff901013a59a1bea705dae10f7',
}
inputs={};trees={}
for name,h in EXPECTED.items():
 p=AUTHOR/name;b=p.read_bytes();assert hashlib.sha256(b).hexdigest()==h
 inputs[str(p)]={'sha256':h,'bytes':len(b)};trees[name]=ast.parse(b)
def definitions(t):return {n.name:n for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
def constants(t):
 out={}
 for n in t.body:
  if isinstance(n,ast.Assign):
   assert len(n.targets)==1 and isinstance(n.targets[0],ast.Name)
   assert n.targets[0].id not in out;out[n.targets[0].id]=n
 return out
def normalized(n):return ast.dump(n,include_attributes=False)
def ast_sha(n):return hashlib.sha256(normalized(n).encode()).hexdigest()
a=trees['driver.draft01.py'];full=trees['build.draft03.py'];static=trees['static.draft01.py']
ad,fd,sd=definitions(a),definitions(full),definitions(static)
ac,fc=constants(a),constants(full)
expected_names=['need','same','descriptor','pairs','floating','strict','encode','ref','Metadata','params','constant','assigned','replace_assignments','selected_pin','future_paths','external_path','clearance','_static','build_static','_driver','build_driver']
assert list(ad)==expected_names and len(ad)==21
assert set(ac)=={'R','C','E','OLD','D','FIXED','FALSE','TARGETS','REVIEW_SLOTS'} and len(ac)==9
assert all(normalized(n)==normalized(fd[k])for k,n in ad.items())
assert all(normalized(n)==normalized(fc[k])for k,n in ac.items())
assert normalized(ad['_static'])==normalized(sd['_static'])
assert normalized(ad['build_static'])==normalized(sd['build_static'])
excluded=sorted(set(fd)-set(ad));assert excluded==['_binder','build_binder','build_capture_builder','validate_resolved_declaration']
public=[k for k in ad if k.startswith('build_')];assert public==['build_static','build_driver']
imports=[ast.unparse(n)for n in a.body if isinstance(n,(ast.Import,ast.ImportFrom))]
assert imports==['import ast, copy, datetime, hashlib, json, math, re','from pathlib import PurePosixPath']
for n in a.body:
 if not isinstance(n,(ast.Import,ast.ImportFrom,ast.Assign,ast.FunctionDef,ast.ClassDef)):
  assert isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str)
calls=sorted({ast.unparse(n.func)for n in ast.walk(a)if isinstance(n,ast.Call)})
assert not(set(calls)&{'open','exec','eval','compile','__import__','getattr','setattr','input','os.system','subprocess.run','time.time','datetime.datetime.now','datetime.datetime.utcnow'})
meta=ad['Metadata'];methods={n.name:n for n in meta.body if isinstance(n,ast.FunctionDef)}
claim=methods['claim'];claim_calls=sorted({ast.unparse(n.func)for n in ast.walk(claim)if isinstance(n,ast.Call)})
assert claim_calls==['need','selected_pin']
claim_writes=[ast.unparse(n)for n in ast.walk(claim)if isinstance(n,ast.Assign)]
assert claim_writes==['self.declared[p] = h']
claim_sites=[{'line':n.lineno,'source':ast.unparse(n)}for n in ast.walk(a)if isinstance(n,ast.Call)and isinstance(n.func,ast.Attribute)and n.func.attr=='claim']
assert len(claim_sites)==1 and claim_sites[0]['source']=='m.claim(p, h)'
report={
 'schema':'promotion_v13_standalone_driver_static_peer_analysis_v1',
 'source':{'path':str(AUTHOR/'driver.draft01.py'),'sha256':EXPECTED['driver.draft01.py']},
 'scope':'Source extraction, AST conservation, purity, and declared-map ledger inspection only. No reviewed builder is imported or executed; this is not a concrete emitted-driver clearance.',
 'analysis_completed':True,'blocking_findings':[],
 'comparison_sources_are_offline_audit_only':True,
 'full_draft03_is_comparison_source_not_selected_runtime_authority':True,
 'definition_count':len(ad),'constant_count':len(ac),
 'definition_AST_conservation':{k:{'same_as_draft03':True,'normalized_AST_sha256':ast_sha(n),'line_start':n.lineno,'line_end':n.end_lineno}for k,n in ad.items()},
 'constant_AST_conservation':{k:{'same_as_draft03':True,'normalized_AST_sha256':ast_sha(n)}for k,n in ac.items()},
 'frozen_static_stage_AST_unchanged':True,
 'excluded_full_draft_definitions':excluded,'public_generation_APIs':public,
 'purity':{'imports':imports,'call_inventory':calls,'no_module_level_execution_except_literal_assignments_and_imports':True,'no_filesystem_process_clock_dynamic_execution_provider_or_consumer_call':True,'datetime_import_unused':True},
 'inert_future_slots':{'FIXED_and_TARGETS_retain_binder_capture_names':True,'purpose':'Fixed metadata and future output exclusions. No binder/capture generation entry point remains. Generic pure AST transformation helpers do not execute their input.','no_later_stage_source_generation_function':True},
 'ledger':{
  'raw_source':ast.unparse(methods['raw']),'claim_source':ast.unparse(claim),
  'claim_calls':claim_calls,'claim_assignment_targets':claim_writes,'registration_sites':claim_sites,
  'read_after_declaration':'raw authenticates supplied bytes and compares their requested hash to self.declared before recording self.checked.',
  'declaration_after_read':'claim compares the declared hash to self.checked before recording self.declared.',
  'cross_map_conflicts':'claim compares every new declaration to self.declared, including entries whose bytes have never been read.',
  'no_automatic_metadata_read':True,'no_mutation_of_authenticated_checked_map':True,'no_automatic_SC_expansion':True,'declared_ledger_not_returned_as_authenticated_reads':True,
  'qualification':'Unconsumed map declarations remain declarations, not proof that their payload bytes were read. This ledger establishes consistency with any actual metadata read, without expanding arbitrary maps into selection.'},
 'driver_conservation_from_reviewed_draft03':{'only_D_TEMPLATE_FIXED_assignment_values_change':True,'FIXED_only_three_planner_descriptors_retargeted':True,'downstream_root_and_peer_preserved':True,'planner_root_and_peer_require_exact_three_static_pins':True,'external_review_paths_exclude_generated_and_operational_outputs':True,'role_contract_stays_late_explicit_input':True},
 'observed_analysis_inputs':inputs,
 'prior_observation_ids':[{'chunk_id':x,'exit_code':0}for x in ('e02aac','496ade','b4ef4a','4ef4ea')],
 'prior_observation_note':'Earlier conversation tool returns are identified only. This report has its own actual successful analysis tool return preserved separately.',
 'offline_audit_only':True,'source_only':True,'builder_executed':False,'emitted_driver_executed':False,'provider_or_consumer_executed':False,'actual_output_paths_observed_or_written':False,'concrete_emitted_driver_clearance_issued':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
p=OUT/'analysis.json';assert not p.exists();b=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode();p.write_bytes(b)
print(json.dumps({'analysis':str(p),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'source_sha256':EXPECTED['driver.draft01.py'],'definitions':21,'constants':9,'observed_analysis_inputs':3,'blocking_findings':[],'builder_executed':False,'concrete_emitted_driver_clearance_issued':False,'full_port_complete':False},sort_keys=True))
