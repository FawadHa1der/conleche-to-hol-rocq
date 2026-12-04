"""Freeze the independent source/design review; no workflow implementation."""
from pathlib import Path
import hashlib
import json
import os
import stat

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = C/'evidence/native-explicit-target-workflow-independent-design-review-v1'
NAME = 'native-explicit-target-workflow-independent-design-review-v1.json'
DOC = 'NATIVE_EXPLICIT_TARGET_WORKFLOW_INDEPENDENT_DESIGN_REVIEW_V1.md'

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(path):
    raw = path.read_bytes()
    return {'path':str(path.relative_to(C)),'sha256':sha(raw),'bytes':len(raw)}

def save(path, raw):
    with path.open('xb') as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)

def jsonraw(value):
    return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()

checks = json.loads((OUT/'checks.json').read_text())
for name,row in checks['checked_inputs'].items():
    path = Path(name)
    assert path.is_relative_to(C) and path.resolve() == path
    st = path.stat()
    assert [st.st_dev,st.st_ino,st.st_mode,st.st_nlink,st.st_size,st.st_mtime_ns,st.st_ctime_ns] == row['identity']
    assert sha(path.read_bytes()) == row['sha256']
inputs = [
    'native-explicit-target-workflow-design-v1.json',
    'NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md',
    'evidence/native-explicit-target-workflow-design-v1/manifest.json',
    'native-explicit-header-census-source-v1.json',
    'evidence/native-explicit-header-census-v1/manifest.json',
    'native-challenge-scope-root-design-direction-v1.json',
    'native-tool-observer-root-design-review-v2.json',
    'evidence/review-native-explicit-target-workflow-design-v1.py',
    'evidence/native-explicit-target-workflow-independent-design-review-v1/checks.json',
    'evidence/native-explicit-target-workflow-independent-design-review-v1/compare-main-source.py',
    'evidence/native-explicit-target-workflow-independent-design-review-v1/main-source-checks.json',
    'evidence/freeze-native-explicit-target-workflow-independent-design-review-v1.py',
]
review = {
    'schema':'native_explicit_target_workflow_independent_design_review_v1',
    'reviewer':'/root/persistent_promotion',
    'author_role_disjoint':True,
    'scope':'Independent repository-retained source/design review, not implementation or actual runtime acceptance.',
    'document':DOC,'document_sha256':sha((C/DOC).read_bytes()),
    'reviewed_design_sha256':'df26a4aaaacf3660f2f39cd2fa1edf5d2992b304f7ab504c09214b659e78853e',
    'design_clear_within_bounded_scope':True,'blocking_findings':[],
    'root_design_review':None,
    'checked_inputs':{name:pin(C/name) for name in inputs},
    'retained_before_after_input_count':checks['checked_input_count'],
    'all_retained_inputs_rechecked_before_freeze':True,
    'source_snapshots':3209,'source_bytes':60307599,'Lean_headers_independently_reconstructed':3207,
    'independent_Lean_parser_execution':False,
    'independent_header_implementation':'Separate Python admitted-subset token cursor; all selected flags and byte/character endpoints checked.',
    'independent_ownership_and_closure_implementation':True,
    'project_source_counts':checks['header_and_closure_counts'],
    'historical_Kraken_rows_not_currently_authenticated':17,
    'candidate_933_count_is_complete_context_facet_or_artifact_registry':False,
    'runtime_bindings_in_candidate_all_null':True,
    'original_target_order_kinds_and_source_pins_preserved':True,
    'nightly_target_addition':'ConLeche.MainTheorem',
    'exact_theorem_source_checked':True,
    'nightly_type_axiom_and_compiled_trust_audit_performed':False,
    'logical_expected_axioms':['propext','Classical.choice','Quot.sound'],
    'changed_shared_Main_sources':5,'additional_vendored_Main_sources':['ConLeche.Util.PtrEq'],
    'negative_source_checker_fixtures':12,'positive_source_checker_fixtures':3,
    'future_workflow_adversarial_fixtures_claimed_complete':False,
    'next_bounded_scope_recommended_not_authorized':[
        'Pure expanded singleton-context/facet/dependency projection and exact expected registry recipes for both hypothetical capabilities, with unresolved installed/Kraken/native-provider obligations explicit.',
        'Separate exact external audit-source, structural type/axiom/dependency serialization and selected-source CLI/output specification; preserve both statements and compiled-trust requirements.'
    ],
    'open_gates':json.loads((C/'native-explicit-target-workflow-design-v1.json').read_text())['open_gates'],
    'current_upstream_or_native_prefix_or_artifact_read':False,
    'actual_process_or_archive_or_lock_operation':False,
    'actual_proof_native_or_runtime_command':False,
    'implementation_authorized':False,'execution_authorized':False,'resource_approved':False,
    'old_D_modified':False,'old_D_satisfied':False,'failed_default_reclassified':False,
    'proof_acceptance':False,'runtime_acceptance':False,'compiler_ABI_ISA_correspondence':False,
    'full_goal_correspondence_replacement':False,'full_port_complete':False,
}
save(C/NAME,jsonraw(review))
save(OUT/NAME,(C/NAME).read_bytes())
save(OUT/DOC,(C/DOC).read_bytes())
save(OUT/'review-source.py',(C/'evidence/review-native-explicit-target-workflow-design-v1.py').read_bytes())
save(OUT/'freeze-review.py',Path(__file__).read_bytes())
for path in OUT.iterdir():
    assert path.is_file() and not path.is_symlink()
    path.chmod(0o444)
files = {p.name:{k:v for k,v in pin(p).items() if k != 'path'} for p in sorted(OUT.iterdir())}
manifest = {'schema':'native_explicit_target_workflow_independent_design_review_manifest_v1',
            'files':files,'proof_acceptance':False,'runtime_acceptance':False,
            'implementation_authorized':False,'execution_authorized':False,'full_port_complete':False}
save(OUT/'manifest.json',jsonraw(manifest))
print(json.dumps({'review':pin(C/NAME),'manifest':pin(OUT/'manifest.json'),
                  'checks':pin(OUT/'checks.json'),'main_source_checks':pin(OUT/'main-source-checks.json')},indent=2))
