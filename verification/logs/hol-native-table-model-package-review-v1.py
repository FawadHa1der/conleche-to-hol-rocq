"""Read-only exact-path table-model endpoint package check. No staging or commit."""
from pathlib import Path
import argparse,hashlib,json
R=Path(__file__).resolve().parents[3];P=R/'port';L=P/'verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--package-sha256',required=True);ap.add_argument('--output',required=True);a=ap.parse_args();out=Path(a.output);assert not out.exists()
file=L/'hol-native-table-model-package-v1.json';assert sha(file)==a.package_sha256;j=load(file)
assert j['paths']==sorted(j['path_sha256'])and len(j['paths'])==len(set(j['paths']))
for rel,h in j['path_sha256'].items():assert (P/rel).is_file()and sha(P/rel)==h,rel
for path,h in j['indexed_input_hashes'].items():assert sha(path)==h,path
prior=L/'hol-native-table-model-proof-metadata-save-paths-v4.json';assert sha(prior)=='22c3812571a8a3af4ca27d080d07ba318e89f0a4ac8a79738a2c1c4cfe55f41d'
for e in load(prior)['stage_paths']:
 rel=str((R/e['path']).relative_to(P));assert j['path_sha256'][rel]==e['sha256']
manifest=load(L/'hol-native-table-model-endpoint-derivatives-v1.json')
for path,e in manifest['archive'].items():assert sha(path)==e['sha256'] and sha(e['source'])==e['sha256']
c=load(L/'hol-native-table-model-proof-attempt1-checkpoint.json');assert sha(L/'hol-native-table-model-proof-attempt1-checkpoint.json')==j['proof_receipt_sha256']=='1edd94ed85caf177241b3c85be71883a30683d4e98d1378e275b99bf7c5b3c50'
assert c['request_bytes']==632 and len(c['request_write_state']['calls'])==2
endpoint=L/'hol-native-table-model-endpoint-review-v1.json';assert sha(endpoint)=='8f0a855364a4ca12e2d4802dc25647d25c0fc1bbd7ff95826815ed03fca462ca';e=load(endpoint)
assert e['checkpoint_sha256']==j['proof_receipt_sha256'] and e['fresh_source_proof_units']==1 and e['old_proofs_replayed_units']==0 and e['ordered_closed_exports']==3 and e['baseline_units']==438 and e['source_axioms']==3
parents=L/'hol-native-table-model-retained-parents-review-v1.json';assert sha(parents)=='e72ad505a5f71b8b09489b152ea92022a03c05d18eb852b864912ff37ef7f8fd';r=load(parents)
assert r['native_count']==14 and r['linux_terminal_historical_count']==48 and not r['linux_live_claim'] and r==e['current_parent_review']
assert j['new_parent_identity']==e['idle']['new_parent']
for row in j['actual_source_units']:
 assert row['original_repository_source']in j['paths'] and sha(P/row['original_repository_source'])==row['source_sha256']==row['compiled_source_sha256']
assert {x['unit']for x in j['actual_source_units']}=={'Source_projection_table_model'}
assert j['preserved_table_proof_stops']==[] and not j['shared_results_or_status_edited']and not j['proof_compiler_queue_or_parent_action_performed_by_packaging']
for name in ['admission','export-audit','server']:assert 'verification/logs/hol-native-table-model-'+name+'-v1.ml'in j['paths']
assert j['controls_prelaunch_free_kib']==3145728 and j['proof_prelaunch_free_kib']==6291456
assert all(x in j['paths']for x in j['explicit_control_only_resource_evidence'])
result=dict(status='table_model_exact_save_package_read_only_verified',package_sha256=sha(file),reviewer_sha256=sha(__file__),exact_stage_paths=len(j['paths']),indexed_input_hashes=len(j['indexed_input_hashes']),proof_receipt_sha256=j['proof_receipt_sha256'],fresh_source_proof_units=1,ordered_closed_exports=3,baseline_units=438,exact_live_native_parents=14,terminal_historical_linux_identities=48,proof_prelaunch6gib_unchanged=True,no_git_mutation_or_parent_action=True)
out.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2))
