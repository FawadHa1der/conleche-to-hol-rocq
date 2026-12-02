"""Read-only exact-path package audit; never stages, commits or changes parents."""
from pathlib import Path
import argparse,hashlib,json
R=Path(__file__).resolve().parents[3];P=R/'port';L=P/'verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
def load(p):return json.loads(Path(p).read_text())
ap=argparse.ArgumentParser();ap.add_argument('--package-sha256',required=True);ap.add_argument('--output');a=ap.parse_args()
file=L/'hol-native-fresh-table-inputs-package-v1.json';assert sha(file)==a.package_sha256;j=load(file)
assert j['paths']==sorted(j['path_sha256'])and len(j['paths'])==len(set(j['paths']))
for rel,h in j['path_sha256'].items():assert (P/rel).is_file()and sha(P/rel)==h,rel
for path,h in j['indexed_input_hashes'].items():assert sha(path)==h,path
for row in load(L/'hol-native-fresh-table-inputs-raw-archive-v1.json')['copies']:
 dst=Path(row['archived']);assert sha(dst)==row['sha256'];src=Path(row['source']).read_bytes();src=src[:row['prefix_bytes']]if 'prefix_bytes'in row else src;assert src==dst.read_bytes(),row['source']
c=load(L/'hol-native-fresh-table-inputs-proof-attempt1-checkpoint.json');assert sha(L/'hol-native-fresh-table-inputs-proof-attempt1-checkpoint.json')==j['proof_receipt_sha256']=='2570e9c9b30e9c4f100504758f45327d30db04b8ffb44c0d7d8546091bfc231e'
assert c['request_bytes']==848 and len(c['request_write_state']['calls'])==2
endpoint=L/'hol-native-fresh-table-inputs-endpoint-review-v1.json';assert sha(endpoint)=='a3bff30734b48fc2ba02d9d8b20bae2c17509f6258b0a367a754f0125e68e12c';e=load(endpoint)
assert e['checkpoint_sha256']==j['proof_receipt_sha256']and e['fresh_source_proof_units']==1 and e['fresh_tactic_helper_units']==1 and e['old_proof_replayed_units']==0 and e['ordered_closed_exports']==1 and e['baseline_units']==434 and e['source_axioms']==3
parents=L/'hol-native-fresh-table-inputs-retained-parents-review-v1.json';assert sha(parents)=='291bad97246698d96577f968152d6854c4ce6d6a28af9a1cff5716104fdcf186';r=load(parents);assert r['native_count']==13 and r['linux_count']==48 and r['all_retained']==61
assert j['new_parent_identity']==e['idle']['new_parent']
for row in j['actual_source_units']:
 assert row['original_repository_source']in j['paths']and sha(P/row['original_repository_source'])==row['source_sha256']
 assert row['compiled_source_sha256']==row['source_sha256']
assert {x['unit']for x in j['actual_source_units']}=={'Source_context_exact','Source_projection_accepted_table_entries_exact'}
assert j['preserved_proof_stops']==[]and not j['shared_results_or_status_edited']and not j['proof_compiler_queue_or_parent_action_performed_by_packaging']
assert 'hol-light/source_context_exact.ml'in j['paths']and 'hol-light/source_projection_accepted_table_entries_exact.ml'in j['paths']
assert all(x in j['paths']for x in ['verification/logs/hol-native-fresh-table-inputs-admission-v1.ml','verification/logs/hol-native-fresh-table-inputs-export-audit-v1.ml','verification/logs/hol-native-fresh-table-inputs-server-v1.ml'])
result=dict(status='fresh_table_inputs_exact_save_package_read_only_verified',package_sha256=sha(file),reviewer_sha256=sha(__file__),exact_stage_paths=len(j['paths']),indexed_input_hashes=len(j['indexed_input_hashes']),proof_receipt_sha256=j['proof_receipt_sha256'],fresh_source_proofs=1,ordered_closed_exports=1,baseline_units=434,retained_parents=61,no_git_mutation_or_parent_action=True)
s=json.dumps(result,indent=2)+'\n'
if a.output:q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
