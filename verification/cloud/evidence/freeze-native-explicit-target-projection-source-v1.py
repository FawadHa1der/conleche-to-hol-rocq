"""Freeze the bounded expanded projection candidate and lossless references."""
from pathlib import Path
import hashlib
import json
import os

C=Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT=C/'evidence/native-explicit-projection-source-v1'
NAME='native-explicit-target-projection-source-v1.json'
DOC='NATIVE_EXPLICIT_TARGET_PROJECTION_SOURCE_SCOPE_V1.md'

def require(ok,why):
    if not ok:raise ValueError(why)

def pin(path):
    h=hashlib.sha256();n=0
    with path.open('rb') as f:
        while True:
            b=f.read(1024*1024)
            if not b:break
            n+=len(b);h.update(b)
    return {'bytes':n,'sha256':h.hexdigest()}

def save(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(0o444)

def jsonbytes(value):return (json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()

input_pins=json.loads((OUT/'input-pins.json').read_text())
for name,row in input_pins.items():
    path=Path(name)
    require(path.is_relative_to(C) and path.resolve()==path,'retained repository path')
    s=path.stat();identity=[s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns]
    require(identity==row['identity'],'retained identity changed: '+name)
    require(pin(path)=={k:row[k] for k in ['bytes','sha256']},'retained bytes changed: '+name)
source_names=[
 'native_explicit_symbolic_recipes_v1.py',
 'evidence/capture-native-explicit-projection-inputs-v1.py',
 'evidence/inspect-native-explicit-projection-frontier-v1.py',
 'evidence/project-native-explicit-symbolic-recipes-v1.py',
 'evidence/index-native-explicit-projection-json-v1.py',
 'evidence/finalize-native-explicit-projection-source-v1.py',
 'evidence/complete-native-explicit-producer-bindings-v1.py',
 'evidence/freeze-native-explicit-target-projection-source-v1.py',
 'NATIVE_EXPLICIT_TARGET_PROJECTION_BOUNDS_V1.md',DOC,
]
reference_names=[
 'native-explicit-target-workflow-root-design-review-v1.json',
 'native-explicit-target-workflow-design-v1.json',
 'NATIVE_EXPLICIT_TARGET_WORKFLOW_DESIGN_V1.md',
 'native-explicit-target-workflow-independent-design-review-v1.json',
 'native_helper_artifact_contract_v2.py',
 'native_helper_context_resolution_v1.py',
 'native_helper_semantics_core_v2.py',
 'native_helper_setup_trace_semantics_v3.py',
 'evidence/native-explicit-header-census-v1/manifest.json',
 'evidence/native-explicit-projection-input-capture-v1/manifest.json',
 'evidence/native-explicit-projection-input-capture-v1/result.json',
 'evidence/native-explicit-projection-input-capture-v1/capture-request.json',
 'evidence/native-explicit-projection-indexed-v1/manifest.json',
 'evidence/native-explicit-projection-indexed-v1/reconstruction-receipt.json',
 'evidence/native-explicit-projection-indexed-v1/frontier.indexed.json',
 'evidence/native-explicit-projection-indexed-v1/projection.indexed.json',
]
references={name:pin(C/name) for name in source_names+reference_names}
summary=json.loads((OUT/'summary.json').read_text())
record=dict(schema='native_explicit_target_projection_source_candidate_v1',
    author='/root/persistent_promotion',document=DOC,document_sha256=references[DOC]['sha256'],
    source_scope='Pure expanded exact-target context/facet/build-output/input-tree recipes under frozen supported models, with explicit unresolved actual/runtime/audit frontiers.',
    root_design_authorization_sha256='d7d9922000fcbf2881297fb3335eb851fb660a75934f37076765de8f46897993',
    references=references,summary=summary,
    exact_ordered_targets_preserved=True,nightly_MainTheorem_added_to_original_twelve=True,
    all_original_model_sources_unchanged=True,retained_input_count=len(input_pins),
    retained_input_manifest={'path':'evidence/native-explicit-projection-source-v1/input-pins.json',**pin(OUT/'input-pins.json')},
    retained_input_bytes_and_identities_unchanged_at_freeze=True,
    original_raw_calculations_preserved={
        'evidence/native-explicit-projection-frontier-v1/frontier.json':{'bytes':119281990,'sha256':'2a8fd2cc0391f11f13d7ce4215c99192764487f68fd92853c50fafa12b04ce60'},
        'evidence/native-explicit-symbolic-projection-v1/projection.json':{'bytes':223208608,'sha256':'20b330145b4d57be6a98d881b105a5c9f28a6c1dfaa9d57af3fc00f0a83ade59'}},
    large_raw_Git_addition_authorized=False,
    lossless_index_reconstructs_exact_original_raw_bytes_and_SHA256=True,
    indexed_representation_is_full_recipes_not_summary=True,archive_or_compression_used=False,
    expected_artifact_counts={
        'conleche':{'hypothetical_false':8960,'hypothetical_true':10080},
        'conagua':{'hypothetical_false':15750,'hypothetical_true':17616}},
    exact_effective_artifact_contexts_and_source_reason_bindings={'path':'evidence/native-explicit-projection-source-v1/producer-bindings.json',**pin(OUT/'producer-bindings.json')},
    sidecar_log_source_directory_recipes={'path':'evidence/native-explicit-projection-source-v1/auxiliary-recipes.json',**pin(OUT/'auxiliary-recipes.json')},
    unresolved_frontier={'path':'evidence/native-explicit-projection-source-v1/unresolved-frontier.json',**pin(OUT/'unresolved-frontier.json')},
    local_Challenge_shared_precompile_needs_checker_s_reached=False,
    nonlocal_header_name_counts={'conleche':16,'conagua':38},
    hypothetical_capabilities_only=True,actual_capabilities=None,actual_ToolFacts=None,
    actual_installed_or_native_provider_map=None,actual_stage_or_build_or_freshness_or_theorem_receipts=None,
    local_expected_build_output_recipes_complete_within_supported_source_models=True,
    actual_complete_filesystem_registry=False,installed_dynamic_or_audit_closure_complete=False,
    independent_source_review=None,root_source_review=None,ready_for_independent_source_review=True,
    new_runtime_worker_stager_observer_or_completed_auditor_implemented=False,
    actual_proof_native_runtime_or_provider_command=False,actual_process_or_lock_operation=False,
    resource_approved=False,native_execution_authorized=False,
    old_D_satisfied=False,old_D_modified=False,failed_default_reclassified=False,
    compiler_ABI_ISA_correspondence=False,full_goal_correspondence_replacement=False,
    proof_acceptance=False,runtime_acceptance=False,full_port_complete=False)
save(C/NAME,jsonbytes(record));save(OUT/NAME,jsonbytes(record))
for name in source_names:
    save(OUT/'source'/Path(name).name,(C/name).read_bytes())
files={str(p.relative_to(OUT)):pin(p) for p in OUT.rglob('*') if p.is_file()}
save(OUT/'manifest.json',jsonbytes(dict(schema='native_explicit_projection_source_manifest_v1',files=files,
    external_references=references,large_raw_files_preserved_but_not_embedded=True,
    proof_acceptance=False,runtime_acceptance=False,full_port_complete=False)))
print(json.dumps(dict(candidate={'path':NAME,**pin(C/NAME)},manifest=pin(OUT/'manifest.json'),
    scope_document=pin(C/DOC),source_files=len(source_names),frozen_members=len(files),
    all_retained_inputs_unchanged=len(input_pins)),indent=2))
