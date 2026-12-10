"""Freeze source-only local-law review and all reviewer attempts."""
from pathlib import Path
import hashlib
import json
import re
import stat

R = Path('/workspace/conleche-to-hol-rocq')
C = 'verification/cloud/'
D = C + 'evidence/name-promotion-f9-scratch-reset-physical-laws-independent-v1/'
A = C + 'evidence/name-promotion-f9-scratch-reset-physical-laws-source-v1/'
PINS = {}

def read(path, expected=None, size=None):
    assert path.startswith(('rocq/', C)) and str(Path(path)) == path and '..' not in Path(path).parts
    assert Path(path).name != '.env' and Path(path).suffix != '.env'
    p = R / path
    assert p.resolve() == p
    s = p.lstat(); assert stat.S_ISREG(s.st_mode) and s.st_nlink == 1
    b = p.read_bytes(); assert p.lstat() == s
    row = {'path': path, 'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
    if expected is not None: assert row['sha256'] == expected, path
    if size is not None: assert len(b) == size, path
    if path in PINS: assert PINS[path] == row
    PINS[path] = row
    return b

def doc(path, expected=None): return json.loads(read(path, expected))

def write(path, data):
    with (R/path).open('x') as f:
        json.dump(data,f,indent=2,sort_keys=True,allow_nan=False);f.write('\n')
    read(path)
    return PINS[path]

retained = doc(D+'retained-input-pins.json')
for row in retained['files']: read(row['path'], row['sha256'], row['bytes'])
author = doc(C+'name-promotion-f9-scratch-reset-physical-laws-source-v1.json',
    '60f825a79969944e22d2e5d3642755da009929924b8f674f07a84ce4789e3049')
doc(A+'manifest.json','7668f7b7a705a32a57ed79026a0b0d83d075d70da31302db7ba333463f014387')
doc(A+'freeze.json','9b1c74c2b66a81fb0d415bd93124ada1150a88255413dc251c6d181908326a70')
own = '''review_source.py review_source_v2.py reviewer-census-correction.json exact-source-check-failure-v1.json exact-source-check-success-v2.json source-check-results.json source-anchors.json retained-input-pins.json test_pure_models.py author-fixture-reproduction.json independent-model-results.json exact-pure-model-collection-v1.json freeze_review.py'''.split()
for name in own: read(D+name)
checks = doc(D+'source-check-results.json')
assert checks['module_count'] == 587 and checks['edge_count'] == 5366 and checks['new_proof_scripts'] == 35
models = doc(D+'independent-model-results.json')
assert models['case_groups'] == models['passed_groups'] == 137 and models['counterexample_groups'] == 8
assert models['guarded_operation_attempts'] == []
assert doc(D+'author-fixture-reproduction.json') == doc(A+'fixture-results.json')
assert doc(D+'exact-source-check-failure-v1.json')['result']['exit_code'] == 1
for name in ['exact-source-check-success-v2.json','exact-pure-model-collection-v1.json']:
    assert doc(D+name)['result']['exit_code'] == 0
selected_owners = {
    'AguaLArenaSlots': ['slotCount','slotOffset','slotStart','slotBase','slotDecode','slotAddress','slotValue'],
    'AguaLArenaRelation': ['TierLayout','SlotsOK','TierRelation','StoreRelation'],
    'AguaLArenaSchema': ['nodeCapacity','field','count'],
    'AguaLArenaSchemas': ['constructorSchema'],
    'AguaLArenaNameStores': ['NameStores'],
    'AguaLArenaNamePhysical': ['NameStringRecord','NameNumberRecord','NameTierObserved','physicalNameNode'],
    'AguaLArenaPool': ['PoolSmall','poolCapacity','PoolOK'],
    'AguaLArenaPoolPrefix': ['PoolSliceLive'],
    'AguaLArenaNameStringSlices': ['RecordSliceLive'],
    'AguaLArenaScratchResetMemory': ['scratchVacMemory','scratchPreMemory','scratchMemoryA','scratchSavedMemory','scratchTopMemory','scratchResetMemory'],
    'AguaLArenaScratchResetCode': ['scratchSlots','scratchCounts','scratchFinishTop','scratchTop'],
    'AguaLArenaScratchResetFrame': ['ScratchFrame','scratch_reset_frame'],
    'AguaLArenaGrowArithmetic': ['grow_arithmetic'],
    'AguaLArenaGrowZeroInterval': ['zero_iterations_effect'],
    'AguaLArenaMemory': ['readWord','read_word_set64','read_word_set64_other','read_word_set64_index'],
    'AguaL': ['tierA','set64','ld64','bound','step'],
    'AguaLFrontStrPutPool': ['pool_ok_small'],
    'AguaLBceLoads': ['ld64_bound']}
owner_anchors = []
for module,names in selected_owners.items():
    path = 'rocq/'+module+'.v'; raw = read(path); text = raw.decode(); lines = raw.splitlines(keepends=True)
    starts = list(re.finditer(r'(?m)^(?:Definition|Fixpoint|Record|Lemma|Theorem)\s+([A-Za-z0-9_]+)',text))
    for name in names:
        found = [(i,m)for i,m in enumerate(starts)if m[1]==name];assert len(found)==1
        i,m = found[0]
        end = starts[i+1].start()if i+1<len(starts)else len(text)
        first,last = text[:m.start()].count('\n')+1,text[:end].count('\n')
        span = b''.join(lines[first-1:last])
        owner_anchors.append({'path':path,'declaration':name,'first_line':first,'last_line':last,
                              'span_sha256':hashlib.sha256(span).hexdigest(),'whole_owner':PINS[path]})
owner_ref = write(D+'owner-anchors.json',{'schema':'f9_physical_laws_independent_owner_anchors_v1',
    'anchors':owner_anchors,'source_only':True,'proof_acceptance':False,'full_port_complete':False})

scope_checks = [
    {'module':'SlotLaws','anchors':['scratch_slot_raw_bound','scratch_slot_raise_free','name_store_scratch_layout','name_store_scratch_slot_bound','name_ordinary_raised_base_free','name_wrap_single_block_range'],
     'finding':'The raw slot bound follows from the existing conditional slotDecode. The ordinary lemma needs base<2^62 and cap<=2^30; NameStores supplies the stricter 2^26 decoded bound for exactly CAnon/CStr/CNum. Their scratch TierLayouts are projected from existing StoreRelation, with no layout premise for the other sixteen tables. The wrap theorem covers one selected scratchVacMemory only.'},
    {'module':'NameFrame','anchors':['scratch_reset_name_record_array','scratch_reset_persistent_name_slots','scratch_reset_other_control','scratch_reset_persistent_name_count','scratch_reset_persistent_name_observed','scratch_reset_persistent_physical_node'],
     'finding':'Concrete record arrays 33/35/37 and tiered pool array0 are outside the literal write set. Persistent slot arrays use low tiers. Count indices34/36/38 are separately preserved by exact CTL write-index analysis, not by arbitrary ScratchFrame. Physical node observations are preserved; full TierRelation/key-map or denotation correspondence is not claimed.'},
    {'module':'PoolLaws','anchors':['scratch_persistent_top_room','scratch_persistent_slice_frontier','scratch_top_zero_pt0_room','scratch_top_zero_frontiers','scratch_top_zero_persistent_slice','pool_ok_does_not_supply_PT0_room'],
     'finding':'PoolOK gives the candidate low frontier bound; RecordSliceLive adds the existing persistent offset<2^40 hypothesis. No extra CoreModeOK or strengthened NameStores bridge is used. Successful zero scratchTop derives PT0 room. Pure top-memory equalities require explicit CTL/PT0 access guards. PoolOK-alone no-PT0 witness is narrow and cannot refute full NameStores plus successful reset.'}
]
limits = [
    'No Rocq parser, tactic elaboration, coqdep, compilation, kernel check or Print Assumptions output was produced. Lexical checks and provisional source dependencies are not authoritative compiler/kernel evidence.',
    'The finite tests are Python integer/list transcriptions, including a checked-top model. They do not execute the AguaL interpreter or an x64 program and do not prove universal statements.',
    'The full ordered nineteen-block final-slot composition, final physical NameStores/nDropScratch, full twelve-clause NWF, persistent denotation and generated lookup bridge are not completed by this three-module packet.',
    'PT0 success/access and frontier facts still require composition through the earlier phases and whole actual invocation. The pure-memory guard hypotheses do not authorize changing the initial NameStores bridge.',
    'Old scratch-slice liveness, PoolSlKeep, scratch-key MemoSound and PNContext preservation are not inferred. Finite-fuel successful execution is not totality.',
    'Existing dependency sources were hash-checked and their selected definitions reviewed; this is not a recursive logical/kernel audit of all587 modules.',
    'Only the finite repository source/control whitelist was read. No original compiled artifacts, generated source paths, environment/process/resource scan, archive, lock or Git access was used.'
]
md = '''# F9 local physical reset laws: independent source review

The three frozen local-law modules pass this bounded source review. Their 35 proof scripts have not been compiled or kernel-checked. No source statement-level blocker was found in the submitted local scope; `proof_acceptance=false` and `full_port_complete=false`.

The reviewer read all three targets, the narrative and fixture/seal sources, and the relevant existing slot, schema, full store relation, memory, pool, lifetime and interpreter-step definitions. All 598 author input pins were checked. An independent comment-aware census reconstructed the same 587-module/5,366-edge provisional closure, with no generated-source resolution. All seven earlier execution modules remain unchanged. New declaration anchors and selected existing owner anchors are included.

SlotLaws preserves the existing hypotheses. Conditional slot decoding bounds raw values; base below 2^62 and capacity at most 2^30 permit an ordinary 2^32 epoch increment without word wrap. The three NameStores relations supply the stronger 2^26 capacity. Their scratch layouts come from the existing full store relations. The single-block zero interval does not impose layouts on the other sixteen blocks and does not yet establish final nineteen-block slot emptiness.

NameFrame uses the literal reset frame for arrays and the exact CTL write set for persistent counts. It preserves name record arrays33/35/37, tiered pool words, name bytes, persistent slot arrays, concrete NameTierObserved and physicalNameNode observations. An arbitrary ScratchFrame is insufficient to preserve CTL count values; the separate index argument is necessary and present. These are not full key-map/TierRelation or canonical denotation theorems.

PoolLaws uses the existing persistent offset bound in RecordSliceLive to eliminate the high scratch-slice alternative. PoolOK bounds the restored low frontier without adding CoreModeOK. Successful zero top-step execution supplies PT0 room; the isolated pure top-memory lemmas state their CTL/PT0 guards explicitly. The finite PoolOK-only no-PT0 example is valid at that narrow scope, and the checked top-step fixture fails its PT0 store. It is not a counterexample to full NameStores plus successful reset and does not justify strengthening the initial bridge.

The guarded pure fixture run passed137 groups, including exact reproduction of all174 author cases and eight explicit boundary/scope counterexamples. Independent groups cover raw-slot/base and capacity limits, zero intervals, invalid non-layout count6, complete PoolOK arithmetic, the checked top-step access matrix, loss of scratch lifetime, all19-block memory transcriptions with non-layout other tables, and CTL-frame insufficiency. These finite Python transcriptions are not Rocq or actual AguaL execution. No prohibited operation was attempted under the fixture guard.

One reviewer harness failure is preserved: the initial unsupported-import check matched ordinary proof variables named Load. The additive successor changes exactly that regex to require a command boundary. The corrected closure census passed. No author bytes were changed, and no compiler attempt occurred. All three author first drafts remain preserved.

Remaining work includes the full ordered reset slot composition, prior-phase PT0/frontier composition, physical NameStores for the dropped graph, full twelve-clause NWF, persistent denotation and generated lookup bridge, followed by separately admitted compilation and recursive kernel audits. Old scratch lifetimes and memo/context preservation are not claimed. This review gives no execution or resource authorization.
'''
narrative_path = C+'NAME_PROMOTION_F9_SCRATCH_RESET_PHYSICAL_LAWS_INDEPENDENT_SOURCE_REVIEW_V1.md'
with (R/narrative_path).open('x')as f:f.write(md)
read(narrative_path)
report_path = C+'name-promotion-f9-scratch-reset-physical-laws-independent-source-review-v1.json'
report = {'schema':'name_promotion_f9_scratch_reset_physical_laws_independent_source_review_v1',
    'source_only':True,'source_review_passed':True,'blocking_source_findings':[],
    'author_candidate':PINS[C+'name-promotion-f9-scratch-reset-physical-laws-source-v1.json'],
    'author_manifest':PINS[A+'manifest.json'],'author_freeze':PINS[A+'freeze.json'],
    'new_targets':[PINS[p]for p in sorted(author['source_files'])],
    'new_declaration_anchors':PINS[D+'source-anchors.json'],'existing_owner_anchors':owner_ref,
    'narrative':PINS[narrative_path],'reviewed_contracts':scope_checks,'limits':limits,
    'source_checks':checks,'pure_case_groups':137,'author_cases_reproduced':174,'negative_scope_witness_groups':8,
    'reviewer_failure_preserved':PINS[D+'reviewer-census-correction.json'],
    'author_candidate_changes_required':False,'all_seven_execution_modules_unchanged':True,
    'NameStores_bridge_weakened_or_strengthened':False,'PT0_existence_inferred_from_PoolOK':False,
    'counterexample_refutes_full_NameStores_successful_reset':False,
    'full_nineteen_block_slot_composition_complete':False,
    'full_physical_NameStores_nDropScratch_complete':False,
    'whole_invoke_PT0_frontier_composition_complete':False,
    'full_twelve_clause_NWF_and_persistent_denotation_complete':False,
    'actual_Rocq_compiler_kernel_or_original_access':False,
    'root_source_acceptance':False,'execution_authorization':False,'proof_acceptance':False,
    'runtime_acceptance':False,'resource_acceptance':False,'full_port_complete':False}
report_ref = write(report_path,report)
for path,pin in list(PINS.items()):read(path,pin['sha256'],pin['bytes'])
members = [PINS[p]for p in sorted(PINS)]
manifest_ref = write(D+'manifest.json',{'schema':'f9_physical_laws_independent_source_manifest_v1',
    'files':members,'file_count':len(members),'file_bytes':sum(p['bytes']for p in members),
    'source_only':True,'proof_acceptance':False,'full_port_complete':False})
freeze_ref = write(D+'freeze.json',{'schema':'f9_physical_laws_independent_source_freeze_v1',
    'report':report_ref,'manifest':manifest_ref,'frozen_members':len(members),
    'source_review_passed':True,'source_only':True,'terminal_collection_is_separate':True,
    'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'report':report_ref,'manifest':manifest_ref,'freeze':freeze_ref,
    'frozen_members':len(members),'source_only':True,'full_port_complete':False},sort_keys=True))
