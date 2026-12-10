"""Finite repository-source reconnaissance. No compiler or descriptor dereference."""
import hashlib
import json
import pathlib
import re

ROOT=pathlib.Path(__file__).resolve().parents[4]
CLOUD=ROOT/'verification/cloud'
OUT=pathlib.Path(__file__).resolve().parent
CAP=CLOUD/'evidence/native-explicit-header-census-v1'
UP=CAP/'sources/conagua'
buffers={}
def read(p):
    assert p.is_relative_to(ROOT)
    data=p.read_bytes();buffers[p]=data;return data
def sha(data):return hashlib.sha256(data).hexdigest()
def ref(p):return {'path':str(p),'sha256':sha(buffers[p])}
def save(p,o):
    with p.open('x') as f:json.dump(o,f,sort_keys=True,indent=2);f.write('\n')

upstream={
 'ConAgua/Arena/Scratch.lean':['scratchCnts','resetTopMem','resetMemA','resetMem','scrSlots','slot1Arrs','vacB','vacS','scrVac','vacW','vacL','preMem','scrHead','scrTail','scratchReset','scratchReset_spec','scratchEnter','scratchDrop'],
 'ConAgua/Arena/ScratchRefine.lean':['poolOK_resetTop','consR_resetP','consR_resetTop','ArenaD.reset','scratchReset_dropScratch','scratchDrop_refines'],
 'ConAgua/Arena/Promote.lean':['promoteClear'],
 'ConAgua/Arena/PromoteTwin.lean':['FlagsEq'],
 'ConAgua/Arena/ArenaRel.lean':['ArenaR'],
 'ConAgua/Arena/DerRelBase.lean':['ArenaD'],
 'ConAgua/Arena/Tiers.lean':['CheckR'],
 'vendor/con-ron/ConRon/Arena/Store.lean':[],
 'vendor/con-ron/ConRon/Arena/Core.lean':[]}
rocq={
 'AguaLArenaTypedNamePromotionWF':['NPromotionWFAt','n_promotion_drop_full','n_promotion_drop_denotation'],
 'AguaLArenaTypedNameWF':['NWFAt'],
 'AguaLArenaTypedNameRank':['n_view_reset','n_live_reset','n_denote_drop_persistent'],
 'AguaLArenaTypedNameProjection':['n_store_graph_drop','n_store_numbers_fit_drop'],
 'AguaLArenaTypedNameStringBytes':['n_drop_strings_valid'],
 'AguaLArenaRelation':['TierLayout','SlotsOK','TierRelation','StoreRelation','tier_relation_empty'],
 'AguaLArenaNameStores':['NameStores'],
 'AguaLArenaPool':['PoolOK'],
 'AguaLArenaPoolPrefix':['PoolSliceLive'],
 'AguaLArenaSlots':['slotBase','slotDecode','slotValue'],
 'AguaLArenaGrowZeroInterval':['grow_zero_effect'],
 'AguaLArenaGrowZeroLoop':['grow_zero_loop'],
 'AguaLMapExec':['map_exec_success'],
 'AguaLArenaNameStringSlices':['RecordSliceLive','NameStringSlices'],
 'AguaLArenaPoolGrow0':['PoolSlKeep'],
 'AguaLArenaNamePromotionMemoSound':['NamePromotionMemoEntry','NamePromotionMemoSound'],
 'AguaLArenaNamePromotionActualContext':['PNContext'],
 'AguaLArenaNamePromotionActualPost':['PNActualPost'],
 'AguaLArenaNamePromotionActualCorollaries':['promote_n_actual_empty_success','promote_n_actual_denotes'],
 'AguaLArenaNamePromotionActual':['pn_actual_pair'],
 'AguaLArenaTypedExprStore':['EStore','eDropScratch'],
 'AguaLArenaTypedState':['AState'],
 'AguaLArenaTypedCoreState':['Caches'],
 'AguaCheckerInstallEntryArrayFrame':['checker_install_entry_arrays'],
 'AguaLFrontResetCode':['frontResetMemory'],
 'AguaLFrontResetState':['reset_scratch_flag'],
 'AguaLPhysicalGlobalState':['physical_gset_state']}
manifest=json.loads(read(CAP/'manifest.json'))
inventory=json.loads(read(CAP/'controls/evidence/native-staging-v1/con-agua-source-inventory.json'))
upstream_pins=[]
for path in upstream:
    p=UP/path;data=read(p);expected=inventory[path]
    assert sha(data)==expected
    captured=manifest['files']['sources/conagua/'+path]
    assert captured['sha256']==expected and captured['bytes']==len(data)
    upstream_pins.append(dict(ref(p),original_upstream_path=path,matched_retained_inventory=True,matched_capture_manifest=True))
for name in rocq:read(ROOT/'rocq'/(name+'.v'))
metadata_names=['name-promotion-actual-pair-f8-root-source-review-v1.json',
 'typed-name-promotion-wf-source-review-v2.json','typed-string-push-writer-cloud-milestone-v1.json',
 'push-writer-actual-independent-review-v4.json','push-writer-repair-linux-source-pins-v2.json',
 'push-writer-repair-linux-dependencies-v2.json','RECURSIVE_NAME_PROMOTION_DESIGN_V1.md',
 'NAME_PROMOTION_ACTUAL_PAIR_F8_SCOPE_V1.md','NAME_PROMOTION_F9_SCRATCH_RESET_RECON_V1.md']
for name in metadata_names:read(CLOUD/name)
root_review=json.loads(buffers[CLOUD/metadata_names[0]])
assert root_review['source_review_passed'] is True and root_review['actual_compilation_or_kernel_check'] is False
assert (root_review['source_modules'],root_review['source_edges'],root_review['source_targets'])==(879,8805,44)
assert sha(buffers[ROOT/'rocq/AguaLArenaNamePromotionActual.v'])=='d119f59271cfd30fb69a0fbdf1d07cb4469de4934a3dcb2de22845f3ae63a323'
milestone=json.loads(buffers[CLOUD/'typed-string-push-writer-cloud-milestone-v1.json'])
accepted=json.loads(buffers[CLOUD/'push-writer-actual-independent-review-v4.json'])
pins=json.loads(buffers[CLOUD/'push-writer-repair-linux-source-pins-v2.json'])
assert milestone['proof_acceptance'] is True and milestone['source_closure_modules']==879
assert milestone['full_port_complete'] is False
assert sha(buffers[CLOUD/'push-writer-repair-linux-source-pins-v2.json'])==milestone['complete_source_pins']['sha256']
assert sha(buffers[CLOUD/'push-writer-repair-linux-dependencies-v2.json'])==milestone['source_plan']['sha256']
baseline=[]
for name in rocq:
    p=ROOT/'rocq'/(name+'.v');current=sha(buffers[p]);old=pins.get(name)
    matches=[v for k,v in accepted['inputs'].items() if k.endswith('/rocq/'+name+'.v')]
    baseline.append(dict(module=name,current_source_sha256=current,
        selected_accepted_push_writer_closure_contains_module=name in pins,
        source_pin_matches_current=old==current,
        accepted_review_source_metadata_matches_current=current in matches,
        original_object_or_receipt_rechecked=False))

spans=[]
decl=re.compile(r'^(?:@\[[^\n]*\]\s*)?(?:Definition|Record|Inductive|Fixpoint|Theorem|Lemma|def|structure|theorem)\s+([A-Za-z0-9_\.]+)',re.M)
for p,names in [(UP/k,v) for k,v in upstream.items()]+[(ROOT/'rocq'/(k+'.v'),v) for k,v in rocq.items()]:
    text=buffers[p].decode();matches=list(decl.finditer(text));lines=text.splitlines(keepends=True)
    for name in names:
        selected=[(i,m) for i,m in enumerate(matches) if m.group(1)==name]
        assert len(selected)==1,(p,name,len(selected))
        i,m=selected[0];first=text.count('\n',0,m.start())+1
        stop=matches[i+1].start() if i+1<len(matches) else len(text)
        last=text.count('\n',0,stop)
        passage=''.join(lines[first-1:last]).encode()
        spans.append(dict(ref(p),declaration=name,first_line=first,last_line=last,
                          span_sha256=sha(passage),scope='declaration through next top-level declaration boundary'))
for relative,first,last,label in [
 ('vendor/con-ron/ConRon/Arena/Store.lean',506,512,'NStore.enableScratch/dropScratch'),
 ('vendor/con-ron/ConRon/Arena/Store.lean',1433,1440,'EStore.enableScratch/dropScratch'),
 ('vendor/con-ron/ConRon/Arena/Core.lean',3681,3705,'flushCaches/dropScratch/enterScratch')]:
    p=UP/relative;lines=buffers[p].decode().splitlines(keepends=True)
    spans.append(dict(ref(p),declaration=label,first_line=first,last_line=last,
                      span_sha256=sha(''.join(lines[first-1:last]).encode()),scope='explicit upstream passage'))
for p,data in buffers.items():assert p.read_bytes()==data,p
save(OUT/'source-input-pins.json',{'schema':'f9_scratch_reset_recon_source_pins_v1',
 'checked_inputs':{str(p):sha(data) for p,data in sorted(buffers.items())},
 'reread_unchanged':True,'external_descriptors_followed':False,'proof_acceptance':False,'full_port_complete':False})
save(OUT/'source-spans.json',{'schema':'f9_scratch_reset_recon_source_spans_v1','spans':spans,
 'proof_acceptance':False,'full_port_complete':False})
save(OUT/'upstream-capture-bindings.json',{'schema':'f9_upstream_retained_source_binding_v1','sources':upstream_pins,
 'capture_manifest':ref(CAP/'manifest.json'),'retained_inventory':ref(CAP/'controls/evidence/native-staging-v1/con-agua-source-inventory.json'),
 'original_source_paths_read':False,'compiled_upstream_acceptance_claimed':False,'proof_acceptance':False,'full_port_complete':False})
save(OUT/'baseline-distinction.json',{'schema':'f9_recon_baseline_distinction_v1','historical_accepted_milestone':ref(CLOUD/'typed-string-push-writer-cloud-milestone-v1.json'),
 'historical_accepted_review':ref(CLOUD/'push-writer-actual-independent-review-v4.json'),
 'current_F8_source_review':ref(CLOUD/'name-promotion-actual-pair-f8-root-source-review-v1.json'),
 'both_closures_count879_but_are_different_scopes':True,'selected_sources':baseline,
 'current_F8_compiled_or_kernel_accepted':False,'new_acceptance':False,'original_runtime_artifacts_checked':False,
 'proof_acceptance':False,'full_port_complete':False})
save(OUT/'bounded-census.json',{'schema':'f9_source_only_discovery_census_v1',
 'search_roots':['rocq/*.v','verification/cloud top-level source/design metadata','retained ConAgua/ConRon Arena sources'],
 'search_patterns':['F9','dropScratch','scratch_reset','scratch_drop','four-store','global reachability',
                    'declarations named ArenaD, CheckR, FlagsEq, CoreRef, EStoreWF or EWF'],
 'actual_reset_name_occurrence':'AguaCheckerInstallEntryArrayFrame call-closure list; frames arrays67/128 only',
 'actual_reset_correspondence_found':False,'upstream_named_global_relation_declaration_found':False,
 'existing_typed_reset':'n_promotion_drop_full and n_promotion_drop_denotation; no actual execution',
 'distinct_front_reset':'CTL70/71/72 and front memos; CTL1 preserved',
 'distinct_temporary_level_reset':'CTL192 only',
 'distinct_physical_global_state':'compiler GSet state correspondence',
 'census_is_bounded_not_an_exhaustive_semantic_absence_proof':True,
 'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'status':'source_only_F9_recon_frozen_inputs','checked_inputs':len(buffers),'source_spans':len(spans),
 'upstream_copies_matched':len(upstream_pins),'selected_current_sources_matching_accepted_metadata':sum(x['source_pin_matches_current'] and x['accepted_review_source_metadata_matches_current'] for x in baseline),
 'actual_execution_or_kernel_check':False,'proof_acceptance':False,'full_port_complete':False}))
