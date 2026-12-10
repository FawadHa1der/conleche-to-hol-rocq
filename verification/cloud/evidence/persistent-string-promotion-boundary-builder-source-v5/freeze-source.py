"""Seal finite source/control evidence; never traverse actual input closures."""
import hashlib,json,pathlib
R=pathlib.Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-boundary-builder-source-v5';P=E/'persistent-string-promotion-recovery-gate-source-v10'
def enc(o):return (json.dumps(o,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
def seal(p,o):
 b=enc(o)
 with p.open('xb')as f:f.write(b)
 return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
names='CONTRACT.md finalize-source.py finalization-tool-collection.json finalization.json finalization.stdout.json finalization.stderr.txt materialize_boundary.py materialize_boundary.draft.py test-final-source.py final-source-test-results.json final-source-test-tool-collection.json final-source-tests.stdout.json final-source-tests.stderr.txt freeze-source.py'.split()
paths=[H/n for n in names]+[P/n for n in ('manifest.json','freeze.json','CONTRACT.md','source_migration.py','recovery_operational_v10.py','guard-command-template.json','conservation-integrated.json')]+[
 C/'persistent-string-promotion-recovery-source-candidate-v10.json',C/'persistent-string-promotion-launcher-candidate-v10.json',
 E/'launch-persistent-string-promotion-actual-v10.py',E/'run-persistent-string-promotion-guard-v10.py',
 C/'persistent-string-promotion-recovery-root-source-review-v10.json',C/'persistent-string-promotion-recovery-independent-source-review-v10.json']
assert len(paths)==len(set(paths));checked={str(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in paths}
assert checked[str(H/'materialize_boundary.py')]=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'
assert checked[str(H/'materialize_boundary.draft.py')]=='c4263df605b4e301682bdd2f99d8cd56e9aa9b4164ca995913ecebf125a7ab5f'
assert checked[str(C/'persistent-string-promotion-recovery-root-source-review-v10.json')]=='6b2d66761dccf5d2a4ed408e90bf4e306ad2d22618c76d7f5fe9230c7de82f23'
assert checked[str(C/'persistent-string-promotion-recovery-independent-source-review-v10.json')]=='df2e67d102bf730f53e76e890876e3f04ca5a25381f38ff7aa3bd841a8f66561'
test=json.loads((H/'final-source-test-results.json').read_bytes());assert test['source_selector_passed']is True and test['actual_prepare_or_materialize_called']is False
manifest=seal(H/'manifest.json',{'schema':'persistent_string_promotion_boundary_builder_source_manifest_v5','checked_files':checked,
 'scope':'Final source and finite source-clearance metadata only; no actual boundary inputs or preparation.',
 'actual_payload_process_resource_archive_or_toolchain_binary_reads':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
source={'path':str(H/'materialize_boundary.py'),'sha256':checked[str(H/'materialize_boundary.py')]}
draft={'path':str(H/'materialize_boundary.draft.py'),'sha256':checked[str(H/'materialize_boundary.draft.py')]}
freeze=seal(H/'freeze.json',{'schema':'persistent_string_promotion_boundary_builder_source_freeze_v5','manifest':manifest,'source':source,'frozen_draft':draft,
 'only_two_source_review_refs_filled':True,'all_other_AST_and_definitions_unchanged':True,'source_selector_test_passed':True,
 'actual_prepare_or_materialize_called':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
candidate=seal(C/'persistent-string-promotion-boundary-builder-source-candidate-v5.json',{'schema':'persistent_string_promotion_boundary_builder_source_candidate_v5',
 'status':'frozen_source_pending_independent_and_root_materializer_clearance','source':source,'manifest':manifest,'freeze':freeze,
 'contract':{'path':str(H/'CONTRACT.md'),'sha256':checked[str(H/'CONTRACT.md')]},'frozen_draft':draft,
 'selected_v10_source_clearances_bound':True,'actual_boundary_preparation_accepted':False,'actual_gate_created':False,
 'ready':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'candidate':candidate,'manifest':manifest,'freeze':freeze,'source':source,'checked_source_control_files':len(checked),'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
