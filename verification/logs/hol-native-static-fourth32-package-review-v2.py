"""Read-only exact-path save-package verification. No staging or commit action."""
from pathlib import Path
import argparse,hashlib,json
R=Path(__file__).resolve().parents[3];P=R/'port';L=P/'verification/logs'
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb')as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
a=argparse.ArgumentParser();a.add_argument('--package-sha256',required=True);a.add_argument('--output');a=a.parse_args()
p=L/'hol-native-static-fourth32-package-v2.json';assert sha(p)==a.package_sha256;j=json.loads(p.read_text())
assert j['paths']==sorted(j['path_sha256'])and len(j['paths'])==len(set(j['paths']))
for rel,h in j['path_sha256'].items():
 q=P/rel;assert q.is_file() and sha(q)==h,rel
for path,h in j['indexed_input_hashes'].items():assert sha(path)==h,path
for rec in json.loads((L/'hol-native-static-fourth32-raw-archive-v1.json').read_text())['copies']:
 dst=Path(rec['archived']);assert sha(dst)==rec['sha256']
 src=Path(rec['source']).read_bytes();src=src[:rec['prefix_bytes']]if 'prefix_bytes'in rec else src
 assert src==dst.read_bytes(),rec['source']
actual=json.loads((L/'hol-native-static-fourth32-warm-attempt1-checkpoint.json').read_text());assert actual['request_bytes']==5292 and len(actual['request_write_state']['calls'])==11
assert any('complete5292-byte eleven-write frame/171' in x for x in j['includes'])
e=json.loads((L/'hol-native-static-fourth32-endpoint-review-v1.json').read_text())
assert e['checkpoint_sha256']==j['warm_receipt_sha256'] and e['ordered_closed_exports']==171 and e['source_axioms']==3
assert sha(L/'hol-native-static-fourth32-endpoint-review-v1.json')=='6416934eef0d5532f5209f250f3dddba512999ad8f441b6168c2b0e8b7fd4ad4'
r=json.loads((L/'hol-native-static-fourth32-retained-parents-review-v1.json').read_text());assert r['native_count']==12 and r['linux_count']==48
assert sha(L/'hol-native-static-fourth32-retained-parents-review-v1.json')=='b9dd5e9b5436285c973366d351029d7c96ddcc1c7b99569c83bb1cf5957eaca5'
assert j['new_parent_identity']==e['idle']['new_parent']
# Authenticate preserved stop records as historical observations; do not
# reinterpret their then-absent directories as present-day assertions.
for rec in j['preserved_stops']:
 q=P/rec['path'];assert sha(q)==rec['sha256'];s=json.loads(q.read_text())
 assert sha(P/rec['log'])==rec['log_sha256']
assert not j['shared_results_or_status_edited'] and not j['proof_compiler_queue_or_parent_action_performed_by_packaging']
out=dict(status='static_fourth32_exact_save_package_read_only_verified',package_sha256=sha(p),reviewer_sha256=sha(__file__),exact_stage_paths=len(j['paths']),indexed_input_hashes=len(j['indexed_input_hashes']),warm_receipt_sha256=j['warm_receipt_sha256'],ordered_closed_exports=171,baseline_units=429,retained_parents=60,no_git_mutation_or_parent_action=True)
s=json.dumps(out,indent=2)+'\n'
if a.output:
 q=Path(a.output);assert not q.exists();q.write_text(s)
print(s,end='')
