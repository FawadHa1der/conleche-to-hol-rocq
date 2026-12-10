"""Freeze reviewed source only; no compiler, runtime, original artifacts or Git."""
from pathlib import Path
import hashlib,json
ROOT=Path('/workspace/conleche-to-hol-rocq');C=ROOT/'verification/cloud';E=C/'evidence';HERE=E/'name-promotion-f9-scratch-reset-execution-independent-v1'
def ref(path,expected=None):
    raw=path.read_bytes();digest=hashlib.sha256(raw).hexdigest();assert expected is None or digest==expected
    return {'path':str(path.relative_to(ROOT)),'sha256':digest,'bytes':len(raw)}
def save(path,value):
    with path.open('x')as f:json.dump(value,f,sort_keys=True,indent=2,allow_nan=False);f.write('\n')
    return ref(path)
checks=json.loads((HERE/'checks.json').read_bytes());inputs=json.loads((HERE/'reviewed-input-pins.json').read_bytes())
assert checks['source_check_count']==146 and checks['fixture_count']==64 and checks['fixture_successes']==40 and checks['fixture_refusals']==24
assert all(c['passed']is True for c in checks['source_checks']+checks['python_transcription_fixtures'])
assert json.loads((HERE/'exact-independent-check-terminal.json').read_bytes())['tool_result']['exit_code']==0
checked={}
for path,item in inputs['files'].items():
    value=ref(ROOT/path,item['sha256']);assert value['bytes']==item['bytes'];checked[str(ROOT/path)]=item['sha256']
own=[p for p in HERE.iterdir()if p.is_file()]
narrative=C/'NAME_PROMOTION_F9_SCRATCH_RESET_EXECUTION_INDEPENDENT_REVIEW_V1.md'
for p in own+[narrative]:checked[str(p)]=ref(p)['sha256']
anchors=ref(HERE/'source-anchors-v2.json')
report=save(C/'name-promotion-f9-scratch-reset-execution-independent-source-review-v1.json',{
    'schema':'name_promotion_f9_scratch_reset_execution_independent_source_review_v1',
    'independent_source_review_passed':True,'blocking_findings':[],
    'scope':'Source-level literal definition, conditional successful execution and frame/epoch audit only; no elaboration, compilation or kernel acceptance.',
    'candidate':ref(C/'name-promotion-f9-scratch-reset-execution-source-v1.json','24615f572647f76988d55b4470eda46801357bcd49c306185bcb540a2a50dede'),
    'root_design':ref(C/'name-promotion-f9-scratch-reset-root-design-review-v1.json','66bd7bb6ceb74c3c06b1c74fe40dcb41ae312811372d299be6fa6d425e074574'),
    'narrative':ref(narrative),'checked_files':checked,'corrected_source_anchors':anchors,
    'read_full_new_modules':['AguaLArenaScratchReset'+p for p in('Code','Memory','Vacate','Frame','Tail','Invoke','Epoch')],
    'new_source_proof_scripts':35,'source_checks':146,'python_transcription_fixtures':{'total':64,'success':40,'checked_failure':24},
    'provisional_dependency_closure':{'modules':60,'edges':358,'targets':7,'independent_lexical_reconstruction':True,'authoritative_coqdep':False},
    'source_conclusions':{
        'all19_slots_and_counts_match_retained_owner_definitions':True,
        'literal_one_parameter_sixteen_local_definition':True,
        'modular_zero_loop_and_mapping_preserved':True,
        'renamed_orientation_and_parameter_preservation_reviewed':True,
        'both_SCB_branches_and_wrap_final_2pow32':True,
        'CTL62_accessibility_derived_from_actual_load_success':True,
        'PT0_actual_store_or_load_checks_retained':True,
        'caller_locals_and_external_word_byte_global_length_frame':True,
        'public_theorem_only_exact_lookup_and_success_premises':True,
        'no_new_layout_capacity_postcondition_callback_or_totality_premise':True,
        'no_new_Axiom_Admitted_Parameter_or_Abort':True},
    'retained_history':{'three_author_first_drafts_unchanged':True,'compiler_attempts':0,
        'reviewer_anchor_metadata_correction':'Original offset-mixed62 rows retained; corrected direct lines in source-anchors-v2.json. No proof source or fixture outcome changed.'},
    'remaining_open':['Rocq elaboration and tactic correctness','actual compilation and recursive kernel audit',
        'concrete generated checker lookup bridge','authoritative dependency analysis',
        'logical scratch-slot decoding from the three name TierLayouts','physical NameStores for nDropScratch',
        'persistent slices and PoolOK after saved-top restoration','full NWF and persistent denotation composition',
        'actual F8 promotion followed by reset','scratch_drop and cache flush','all four stores ArenaD CheckR and reachability',
        'compiler ABI and actual x64 correspondence','final recursive port audit'],
    'actual_compiler_or_kernel_executed':False,'actual_Rocq_or_Lean_execution':False,
    'original_artifacts_processes_resources_environment_locks_or_Git_accessed':False,
    'full_physical_name_reset_correspondence_complete':False,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
paths={Path(p)for p in checked}|{ROOT/report['path']}
manifest=save(HERE/'manifest.json',{'schema':'f9_reset_execution_independent_source_manifest_v1',
    'files':{str(p.relative_to(ROOT)):ref(p)for p in sorted(paths)},'member_count':len(paths),
    'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
freeze=save(HERE/'freeze.json',{'schema':'f9_reset_execution_independent_source_freeze_v1',
    'report':report,'manifest':manifest,'source_only':True,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report['sha256'],'manifest':manifest['sha256'],'freeze':freeze['sha256'],
    'members':len(paths),'source_checks':146,'python_fixtures':64,'compiler_kernel_executed':False,'full_port_complete':False}))
