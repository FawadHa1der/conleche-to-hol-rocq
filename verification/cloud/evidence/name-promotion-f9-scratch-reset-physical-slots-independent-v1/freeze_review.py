"""Freeze the independent bounded physical-slot source review."""
from pathlib import Path
import hashlib
import json
import re
import stat

R=Path('/workspace/conleche-to-hol-rocq')
C='verification/cloud/'
D=C+'evidence/name-promotion-f9-scratch-reset-physical-slots-independent-v1/'
A=C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-v1/'
PINS={}

def read(path,expected=None,size=None):
    assert path.startswith(('rocq/',C))and str(Path(path))==path and '..'not in Path(path).parts
    assert Path(path).name!='.env'and Path(path).suffix!='.env'
    p=R/path;assert p.resolve()==p
    ident=lambda s:(s.st_dev,s.st_ino,s.st_mode,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)
    s=p.lstat();assert stat.S_ISREG(s.st_mode)and s.st_nlink==1
    b=p.read_bytes();assert ident(p.lstat())==ident(s)
    row={'path':path,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
    if expected is not None:assert row['sha256']==expected,path
    if size is not None:assert len(b)==size,path
    if path in PINS:assert PINS[path]==row
    PINS[path]=row;return b

def doc(path,expected=None):return json.loads(read(path,expected))

def write(path,value):
    with(R/path).open('x')as f:json.dump(value,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    read(path);return PINS[path]

retained=doc(D+'retained-input-pins-v2.json')
for row in retained['files']:read(row['path'],row['sha256'],row['bytes'])
own='''review_and_test.py review_and_test_v2.py reviewer-warning-correction.json exact-review-and-test-collection-v1.json exact-review-and-test-collection-v2.json source-check-results.json source-check-results-v2.json source-anchors.json source-anchors-v2.json author-fixture-reproduction.json author-fixture-reproduction-v2.json independent-model-results.json independent-model-results-v2.json retained-input-pins.json retained-input-pins-v2.json freeze_review.py'''.split()
for name in own:read(D+name)
for name in ['source-check-results','source-anchors','author-fixture-reproduction','independent-model-results','retained-input-pins']:
    assert read(D+name+'.json')==read(D+name+'-v2.json')
terminal_path=C+'evidence/name-promotion-f9-scratch-reset-physical-slots-source-terminal-v1.json'
terminal=doc(terminal_path,'bd1b7ad0845e0f1e06cfcadd3c048839d4c79bf2733fd51fd2e4328ed1d15f7c')
assert type(terminal['tool_result']['exit_code'])is int and terminal['tool_result']['exit_code']==0
assert terminal['prior_failed_freeze_attempts_for_this_packet']==0
candidate_path=C+'name-promotion-f9-scratch-reset-physical-slots-source-v1.json'
candidate=doc(candidate_path,'4805785e47415562787967f807d411858504f17cb4c2598209f70b7007bba4a4')
doc(A+'manifest.json','fe943d6f000eb0c51eab5f5a7b59ea488222cc190dacf29be86a37cf9244f7ff')
doc(A+'freeze.json','338e839f7b80b405a831b0c49345a4e9835c825c57aa7fd7f06fc40e0e590f6e')
prior_peer_path=C+'name-promotion-f9-scratch-reset-physical-laws-independent-source-review-v1.json'
prior_peer=doc(prior_peer_path,'aa9b7279d5a3d3aa45463fb6683adc31604cc765cf59ebf4e9b86a8056f68323')
assert prior_peer['source_review_passed']is True and prior_peer['proof_acceptance']is False
for path,digest in [
    (C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/manifest.json','4bae2315f2c30a800e229058097d494231b869df4c0a5dbaf02397cb76b48a17'),
    (C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/freeze.json','612993728b4b54b63de8db72e16f96866e882f84799fcef7ca25032ac6505652'),
    (C+'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-freeze-collection-v1.json','65fc43b30574dcddfcdb24850e0035d6f5b093247672d9b0ab69a27bf77ff987')]:read(path,digest)
checks=doc(D+'source-check-results-v2.json');models=doc(D+'independent-model-results-v2.json')
assert checks['modules']==429 and checks['edges']==4139 and checks['new_uncompiled_scripts']==19
assert models['groups']==models['passed']==150 and models['counterexample_groups']==4 and models['guarded_operation_attempts']==[]
for name in ['exact-review-and-test-collection-v1.json','exact-review-and-test-collection-v2.json']:
    assert doc(D+name)['result']['exit_code']==0
assert 'SyntaxWarning'not in doc(D+'exact-review-and-test-collection-v2.json')['result']['output']

owners={
    'AguaLArenaScratchResetCode':['scratchSlots','scratchCounts','scratchHead','exactScratchReset'],
    'AguaLArenaScratchResetMemory':['scratchZeroMemory','scratchVacMemory','scratchVacList','scratchPreMemory','scratchResetMemory'],
    'AguaLArenaScratchResetFrame':['scratch_vac_list_frame','scratch_reset_frame'],
    'AguaLArenaScratchResetSlotLaws':['name_store_scratch_layout','name_store_scratch_slot_bound','name_ordinary_raised_base_free','name_wrap_single_block_range'],
    'AguaLArenaScratchResetEpoch':['scratch_reset_epoch'],
    'AguaLArenaScratchResetInvoke':['scratch_head_success','scratch_reset_success'],
    'AguaLArenaSlotGeometry':['slot_address_value'],
    'AguaLArenaSlots':['slotCount','slotOffset','slotAddress','slotValue'],
    'AguaLArenaRelation':['TierLayout','StoreRelation'],
    'AguaLArenaNameStores':['NameStores']}
anchors=[]
for module,names in owners.items():
    path='rocq/'+module+'.v';raw=read(path);text=raw.decode();lines=raw.splitlines(keepends=True)
    starts=list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Record|Lemma|Theorem)\s+(\w+)',text))
    for name in names:
        found=[(i,m)for i,m in enumerate(starts)if m[1]==name];assert len(found)==1
        i,m=found[0];end=starts[i+1].start()if i+1<len(starts)else len(text)
        lo,hi=text[:m.start()].count('\n')+1,text[:end].count('\n')
        anchors.append({'path':path,'declaration':name,'first_line':lo,'last_line':hi,'owner':PINS[path],
                        'span_sha256':hashlib.sha256(b''.join(lines[lo-1:hi])).hexdigest()})
owner_ref=write(D+'owner-anchors.json',{'schema':'f9_physical_slots_independent_owner_anchors_v1',
    'anchors':anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})
md='''# F9 final logical slots: independent source review

The two frozen modules pass this bounded source review. Their19 proof scripts remain uncompiled. The reviewer found no statement-level source blocker; no compiler, kernel, actual runtime or proof acceptance follows.

Both targets, their full narrative and fixture/seal sources, and the relevant existing epoch, invocation and slot-geometry definitions were read. All614 author input pins were checked. The independent lexical dependency census reconstructs429 modules and4,139 edges, with no generated-source resolution. All seven execution modules and all three preceding local-law modules remain unchanged. The prior local-laws peer report is explicitly pinned.

SelectedArray proves selected-array congruence and a list-fold projection using only NoDup and membership. The literal nineteen identifiers are distinct. Earlier/later vacates can affect their own arrays without changing the selected array or its derived header/cursor. Exact CTL/PT0 writes affect low tiers, so the final selected high-tier array equals its single vacate in the wrap branch and the original array in the ordinary branch. No other-table layout, capacity, divisibility, successful-call or callback premise is added.

LogicalSlots specializes to CAnon/CStr/CNum. Their existing NameStores relations supply layouts and decoded-value bounds. The single-block zero interval lies beyond header indices0/1 and contains every layout-valid value address; this establishes preserved headers/addresses and wrap zeros. The ordinary branch uses the existing bounded raw-slot epoch argument. Combining the exact array projection and CTL62 epoch theorem establishes final logical emptiness across the complete reset memory. Size and header preservation carry the scratch layouts forward.

The pure emptiness theorem explicitly requires initial CTL62 accessibility. The successful-call corollary does not add that guard to NameStores: it obtains it from scratch_reset_success, using exact lookup of exactScratchReset and the successful finite-fuel invoke equation for scratch_reset[0]. It does not prove totality or the generated checker lookup bridge.

Guarded pure checks passed150 groups, including exact replay of174 prior and135 new author cases. Independent cases cover all19 selected projections under forward/reverse/rotated orders, count0/1/4/6/8/12/31, modular offsets, unrelated-memory congruence and both reset branches. Four counterexamples preserve the necessity of distinctness, membership, layout for header preservation and CTL62 access for the pure slot result. The name-model fixtures supply layout/decoded-capacity arithmetic; they are not full NameStores witnesses or actual successful interpreter calls.

The first reviewer run passed with one nonfatal Python lexical warning from adjacent text ==0for. Its exact output/source remain preserved. The successor inserts one space, verifies an identical AST before output-name substitutions, and reruns to fresh files without the warning. All five successor result files are byte-identical to their predecessors. The author's two drafts and failed filename-only source search remain retained. No author bytes changed and no compiler attempt occurred.

Full physical NameStores/nDropScratch, final count/flag composition, persistent complete TierRelation/key/hash/map preservation, invocation-to-pool/PT0/frontier composition, PoolOK and NameStringSlices, twelve-clause NWF, denotation, F8 composition and generated lookup remain open. Actual dependency analysis, compilation and recursive kernel audits are still required. `full_port_complete=false`.
'''
narrative_path=C+'NAME_PROMOTION_F9_SCRATCH_RESET_PHYSICAL_SLOTS_INDEPENDENT_SOURCE_REVIEW_V1.md'
with(R/narrative_path).open('x')as f:f.write(md)
read(narrative_path)
report_path=C+'name-promotion-f9-scratch-reset-physical-slots-independent-source-review-v1.json'
report={'schema':'name_promotion_f9_scratch_reset_physical_slots_independent_source_review_v1',
    'source_only':True,'source_review_passed':True,'blocking_source_findings':[],
    'candidate':PINS[candidate_path],'author_manifest':PINS[A+'manifest.json'],'author_freeze':PINS[A+'freeze.json'],
    'author_terminal':PINS[terminal_path],'prior_local_laws_peer_report':PINS[prior_peer_path],
    'new_modules':[PINS[p]for p in sorted(candidate['source_files'])],
    'new_declaration_anchors':PINS[D+'source-anchors-v2.json'],'existing_owner_anchors':owner_ref,
    'narrative':PINS[narrative_path],'source_checks':checks,'pure_model_results':PINS[D+'independent-model-results-v2.json'],
    'pure_groups':150,'author_prior_cases_reproduced':174,'author_new_cases_reproduced':135,'scope_counterexamples':4,
    'reviewer_warning_history':PINS[D+'reviewer-warning-correction.json'],
    'all_nineteen_projection_requires_only_distinctness_membership':True,
    'exact_three_name_existing_layout_and_slot_bound_hypotheses':True,
    'actual_finite_success_corollary_derives_CTL62_guard':True,
    'other_sixteen_layout_or_capacity_assumptions_added':False,'postcondition_callbacks_added':False,
    'NameStores_bridge_changed':False,'author_source_changes_required':False,
    'new_proof_scripts_compiled':False,'source_closure_is_authoritative_coqdep':False,
    'full_physical_NameStores_nDropScratch_complete':False,
    'full_pool_PT0_invocation_composition_complete':False,
    'full_twelve_clause_NWF_denotation_or_F8_composition_complete':False,'generated_lookup_bridge_complete':False,
    'original_artifact_provider_or_generated_source_access':False,
    'environment_process_resource_archive_lock_or_Git_access':False,
    'actual_Rocq_compiler_kernel_execution':False,'execution_authorization':False,'root_source_acceptance':False,
    'proof_acceptance':False,'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False,
    'limits':['Source and finite Python model review only; no Rocq parser/tactic/kernel result.',
              'New logical-slot composition does not establish full StoreRelation, NWF or persistent denotation.',
              'Exact successful-call premise is conditional and does not establish termination or actual observed execution.',
              'Existing closure source hashes do not replace recursive logical/kernel audits.']}
report_ref=write(report_path,report)
for path,pin in list(PINS.items()):read(path,pin['sha256'],pin['bytes'])
members=[PINS[p]for p in sorted(PINS)]
manifest_ref=write(D+'manifest.json',{'schema':'f9_physical_slots_independent_source_manifest_v1',
    'files':members,'file_count':len(members),'file_bytes':sum(p['bytes']for p in members),
    'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref=write(D+'freeze.json',{'schema':'f9_physical_slots_independent_source_freeze_v1',
    'report':report_ref,'manifest':manifest_ref,'frozen_members':len(members),'source_review_passed':True,
    'source_only':True,'terminal_collection_is_separate':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,
    'frozen_members':len(members),'source_only':True,'full_port_complete':False},sort_keys=True))
