"""Freeze source-only pool review, additive correction and all witness history."""
from pathlib import Path
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq');C='verification/cloud/'
D=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-source-v1/'
V2=C+'evidence/name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2/'
PINS={}
def read(path,sha=None,size=None):
    assert path.startswith(('rocq/',C))and str(Path(path))==path and '..'not in Path(path).parts
    assert Path(path).name!='.env'and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    ident=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
    raw=p.read_bytes();assert ident(p.lstat())==ident(s)
    row={'path':path,'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    if sha is not None:assert row['sha256']==sha,path
    if size is not None:assert len(raw)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return raw
def doc(path,sha=None):return json.loads(read(path,sha))
def write(path,value):
    with(R/path).open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    read(path);return PINS[path]

for name in ['retained-input-pins-v1.json','retained-input-pins-v2.json']:
    for row in doc(D+name)['files']:read(row['path'],row['sha256'],row['bytes'])
own='''probe_header_order_v1.py header-order-witness-v1.json exact-header-order-witness-collection-v1.json header-order-witness-freeze-v1.json review_source.py source-check-results-v1.json source-anchors-v1.json retained-input-pins-v1.json exact-source-check-collection-v1.json test_corrected_fixture.py author-fixture-reproduction-v2.json corrected-fixture-independent-results-v2.json retained-input-pins-v2.json exact-corrected-fixture-collection-v2.json freeze_review.py'''.split()
for name in own:read(D+name)
base_path=C+'name-promotion-f9-scratch-reset-pool-composition-source-v1.json'
base=doc(base_path,'85676cd878d0884a06d7468b49a9f53f9fc276508e3c1a22b76632fb423264c6')
correction_path=C+'name-promotion-f9-scratch-reset-pool-composition-fixture-correction-v2.json'
correction=doc(correction_path,'998d59c3712d573a6e6ce67854affe9d23268f1dd4d4b342571e9f72fc72f05c')
for path,sha in [(A+'manifest.json','a55330153ab3b323a6bdf5550a88b5fb563973f7d4eb503293a104724ec5d5e1'),
                 (A+'freeze.json','e13e8021b5b4d4bf621c6f79925904c6ef8c2e85e9255a6aff6ec68d70ea0307'),
                 (V2+'manifest.json','02c303323ff123774703a1ec1254c9e22ed7f91a6299ac637094120acc8d43c8'),
                 (V2+'freeze.json','b9e6badd9f1fb946ad13e35ef2c35d7ca6a2c958e408f44c8405e75becc721d3')]:read(path,sha)
checks=doc(D+'source-check-results-v1.json');results=doc(D+'corrected-fixture-independent-results-v2.json')
assert checks['new_uncompiled_proof_scripts']==24 and checks['provisional_modules']==590 and checks['provisional_edges']==5411
assert results['groups']==results['passed']==348 and results['counterexample_groups']==3 and results['guarded_operation_attempts']==[]
reproduction=doc(D+'author-fixture-reproduction-v2.json')
assert reproduction['prior_laws']['passed']==174 and reproduction['prior_slots']['passed']==135 and reproduction['corrected_pool']['passed']==495
assert doc(D+'header-order-witness-v1.json')['candidate_source_review_passed']is False
for name in ['exact-header-order-witness-collection-v1.json','exact-source-check-collection-v1.json','exact-corrected-fixture-collection-v2.json']:
    assert doc(D+name)['result']['exit_code']==0
assert correction['all_three_Rocq_theorem_modules_unchanged']is True
assert correction['V1_fixture_result_249_is_not_faithful_header_order_evidence']is True

owner_names={
 'AguaLArenaScratchResetCode':['scratchVacB','scratchHead','scratchTail','scratchTop','scratchFinishTop','scratchCounts','exactScratchReset'],
 'AguaLArenaScratchResetMemory':['scratchPreMemory','scratchMemoryA','scratchSavedMemory','scratchTopMemory','scratchResetMemory'],
 'AguaLArenaScratchResetTail':['scratch_zero_ctl_run','scratch_tail_success'],
 'AguaLArenaScratchResetInvoke':['scratch_head_success','scratch_reset_success'],
 'AguaLArenaScratchResetPoolLaws':['scratchPersistentTop','scratch_persistent_top_room','scratch_persistent_slice_frontier','scratch_top_zero_pt0_room','scratch_top_zero_frontiers'],
 'AguaLArenaScratchResetNameFrame':['scratch_reset_name_field','scratch_reset_persistent_name_count'],
 'AguaLArenaScratchResetFrame':['scratch_reset_frame'],
 'AguaLArenaPool':['PoolOK','poolCapacity'],
 'AguaLArenaPoolPrefix':['PoolSliceLive'],
 'AguaLArenaNameStringSlices':['RecordSliceLive','NameStringSlices'],
 'AguaLArenaSchemas':['constructorSchema']}
anchors=[]
for module,names in owner_names.items():
    path='rocq/'+module+'.v';raw=read(path);text=raw.decode();lines=raw.splitlines(keepends=True)
    decls=list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Record|Theorem|Lemma)\s+(\w+)',text))
    for name in names:
        found=[(i,m)for i,m in enumerate(decls)if m[1]==name];assert len(found)==1
        i,m=found[0];end=decls[i+1].start()if i+1<len(decls)else len(text)
        lo,hi=text[:m.start()].count('\n')+1,text[:end].count('\n')
        anchors.append({'path':path,'declaration':name,'first_line':lo,'last_line':hi,'owner':PINS[path],
                        'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
owner_ref=write(D+'owner-anchors.json',{'schema':'f9_pool_composition_independent_owner_anchors_v1',
    'anchors':anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
md='''# F9 pool composition: independent source review

The three Rocq source modules, together with the additive V2 fixture correction, pass this bounded source review. All 24 proof scripts remain uncompiled. The independent review found one fixture defect in V1; its source, successful witness collection and three counterexamples remain preserved. No theorem premise or proof script changed to resolve it.

V1's checked-list fixture read a vacate count at header index 0 before the cursor at index 1. Both the retained Lean vacB and literal Rocq scratchVacB read index 1 first. Empty headers therefore produced the wrong first failure, and one-word or complete headers also had reversed event order. V2 swaps only those two assignments in the entire checked model, changes the expected empty-header failure and adds ordering regressions. The prior 249 passing checks are historical evidence for the incorrect transcription, not faithful event-order evidence.

The reviewer read all three targets, their narrative and fixture/seal sources, the full correction and supporting existing tail/invocation definitions. All 632 original input pins and all 647 successor input pins were rehashed. An independent lexical census reconstructed the same 590-module, 5,411-edge provisional closure. All twelve earlier execution/local-law/slot modules and the three new theorem targets remain unchanged. All three initial drafts are retained. No generated or original artifact paths were followed.

PoolAccess obtains PT0 room from the successful zero top step, transports it through successful tail execution and phase length invariance, then through the head and complete finite-fuel invocation. The exact successful-call premise supplies CTL62 access, which implies CTL0 room. The head and phase A preserve both pool observations. Their composition with the guarded top-memory law proves final top and saved top equal the initial restored frontier q, in both SCB branches. The pure memory theorem retains explicit access guards; successful-call corollaries derive them rather than strengthening an initial invariant.

PoolResult uses the existing PoolOK bounds to place q within the low pool and below 2^40. Exact reset sizes preserve capacity; q's index equals q and its tier is zero. This establishes final PoolOK. The existing persistent offset bound in RecordSliceLive eliminates the old scratch alternative, placing the entire persistent slice below q. No extra CoreModeOK, NameStores premise or callback is introduced.

Slices derives room for CTL37 from CTL62 access, proves the selected count write is zero and that later zero stores and the top step preserve it. The persistent case uses the earlier concrete count/field frame and persistent slice law. The scratch case is vacuous because its final string count is zero. Thus the complete NameStringSlices predicate follows from initial PoolOK and NameStringSlices plus successful literal zero-reset invocation. This does not preserve old scratch slice lifetime or establish full physical NameStores.

Guarded independent testing reproduced all 495 corrected author cases and the 309 earlier cases. It passed 348 review groups, including complete event-stream comparisons against a separately written literal checked-memory transcription, every selected table's empty/one-word/zero-count header boundary, modular and partially failing writes, missing PT0/CTL access, both pool tiers, empty/endpoint frontiers, restored PoolOK and the complete current-slice predicate. Three additional scope counterexamples preserve the necessity of initial PoolOK and the persistent offset condition and show old scratch lifetime loss. These are finite Python models, not Rocq or actual AguaL execution. No guarded prohibited operation was attempted.

The final report accepts the V1 theorem sources only as source candidates together with corrected V2 fixture evidence. Actual dependency analysis, tactic elaboration, compilation and recursive kernel audits are still open. Full NameStores/nDropScratch, all final name counts/flag and persistent table/key/hash/map correspondence, twelve-clause NWF, denotation, F8 composition and generated lookup remain incomplete. There is no execution/resource authorization or totality claim. `full_port_complete=false`.
'''
narrative_path=C+'NAME_PROMOTION_F9_SCRATCH_RESET_POOL_COMPOSITION_INDEPENDENT_SOURCE_REVIEW_V1.md'
with(R/narrative_path).open('x')as f:f.write(md)
read(narrative_path)
report_path=C+'name-promotion-f9-scratch-reset-pool-composition-independent-source-review-v1.json'
report={'schema':'name_promotion_f9_scratch_reset_pool_composition_independent_source_review_v1',
 'source_only':True,'source_review_passed':True,'accepted_bundle':'unchanged V1 theorem sources plus additive V2 checked-fixture correction',
 'V1_checked_fixture_alone_source_accepted':False,'blocking_current_bundle_findings':[],
 'theorem_source_candidate':PINS[base_path],'fixture_correction_candidate':PINS[correction_path],
 'author_V1_manifest':PINS[A+'manifest.json'],'author_V1_freeze':PINS[A+'freeze.json'],
 'author_V2_manifest':PINS[V2+'manifest.json'],'author_V2_freeze':PINS[V2+'freeze.json'],
 'new_targets':[PINS[p]for p in sorted(base['source_files'])],
 'new_declaration_anchors':PINS[D+'source-anchors-v1.json'],'existing_owner_anchors':owner_ref,
 'narrative':PINS[narrative_path],'source_checks':checks,
 'resolved_findings':[{'id':'F9-POOL-FIXTURE-HEADER-ORDER','status':'resolved_in_V2_only',
    'witness':PINS[D+'header-order-witness-v1.json'],'witness_freeze':PINS[D+'header-order-witness-freeze-v1.json'],
    'description':'V1 reversed header reads. V2 checked-model AST equals V1 after only cursor/count assignment swap; four other helper ASTs are unchanged.',
    'Rocq_theorem_source_or_premise_changed':False}],
 'independent_results':PINS[D+'corrected-fixture-independent-results-v2.json'],
 'author_corrected_cases_reproduced':495,'author_prior_cases_reproduced':309,'independent_pure_groups':348,
 'additional_scope_counterexamples':3,'no_prohibited_fixture_operations_observed':True,
 'full_invocation_PT0_access_source_statement_reviewed':True,'full_reset_top_and_saved_q_source_statement_reviewed':True,
 'final_PoolOK_and_persistent_RecordSliceLive_source_statements_reviewed':True,
 'CTL37_zero_and_complete_NameStringSlices_source_statements_reviewed':True,
 'new_initial_invariant_or_postcondition_callback':False,'NameStores_bridge_changed':False,
 'all_prior_frozen_sources_unchanged':True,'all_three_new_Rocq_targets_unchanged':True,
 'full_physical_NameStores_nDropScratch_complete':False,'full_NWF_denotation_or_F8_correspondence_complete':False,
 'generated_lookup_bridge_complete':False,'old_scratch_lifetime_preservation_claimed':False,
 'compiler_kernel_or_actual_interpreter_execution':False,'source_closure_is_authoritative_coqdep':False,
 'original_artifact_provider_environment_process_resource_archive_lock_or_Git_access':False,
 'root_source_acceptance':False,'execution_authorization':False,'proof_acceptance':False,
 'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False,
 'limits':['Finite Python models and source reading are not tactic/kernel evidence.',
           'Successful invocation premises are mathematical conditions, not observed actual execution or totality.',
           'Existing dependency pins do not establish a recursive logical audit of their proofs.',
           'Full physical name-store, NWF and canonical-denotation correspondences remain open.']}
report_ref=write(report_path,report)
for path,row in list(PINS.items()):read(path,row['sha256'],row['bytes'])
members=[PINS[p]for p in sorted(PINS)]
manifest_ref=write(D+'manifest.json',{'schema':'f9_pool_composition_independent_source_manifest_v1','files':members,
    'file_count':len(members),'file_bytes':sum(r['bytes']for r in members),'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(D+'freeze.json',{'schema':'f9_pool_composition_independent_source_freeze_v1','report':report_ref,
    'manifest':manifest_ref,'frozen_members':len(members),'source_review_passed':True,'source_only':True,
    'terminal_collection_is_separate':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,'frozen_members':len(members),
    'source_only':True,'full_port_complete':False},sort_keys=True))
