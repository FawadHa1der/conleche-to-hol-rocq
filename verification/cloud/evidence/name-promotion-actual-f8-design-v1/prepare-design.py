"""Repository-source-only F8 design provenance; no proof or native access."""
import hashlib,json,re
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence/name-promotion-actual-f8-design-v1'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,d):
 with p.open('x')as f:json.dump(d,f,sort_keys=True,indent=2);f.write('\n')
module_names=['AguaLArenaTypedNamePromotionWF','AguaLArenaTypedNamePersistentOps','AguaLArenaTypedNamePersistentWF','AguaLArenaTypedNamePersistentOverlays','AguaLArenaTypedNamePersistentDenotation','AguaLArenaPersistentAnonPromotion','AguaLArenaPersistentNumberPromotion','AguaLArenaPersistentStringPromotion','AguaLArenaNameAnonPromotionBracket','AguaLArenaNameNumberPromotionBracket','AguaLArenaNameStringPromotionBracket','AguaLArenaNameStringPromotionPreparation','AguaLTypedNameStringInternActual','AguaLArenaNamePromotionMemoCodec','AguaLArenaNamePromotionMemoSound','AguaLArenaNamePromotionMemoPhysical','AguaLArenaNamePromotionMemoFrames','AguaLArenaNamePromotionMemoCalls','AguaLArenaNamePromotionReadback','AguaLArenaTypedNamePromotionReaders','AguaLArenaNamePromotionReaderExpr','AguaLArenaTypedNamePromotionChecked','AguaLArenaTypedNamePromotionExtension','AguaLArenaTypedNamePromotionMeaning','AguaLArenaTypedNamePromotionSuccess','AguaLArenaNamePromotionControl','AguaLArenaNamePromotionArmTrace','AguaLArenaNamePromotionOuterTrace','AguaLArenaNamePromotionPutTrace','AguaLArenaNamePromotionSavedCalls','AguaLArenaNameLiveSliceFrame','AguaLArenaPoolGrow0','AguaLArenaProtectedMemos','AguaLArenaNullaryPushCode']
control_names=['RECURSIVE_NAME_PROMOTION_DESIGN_V1.md','recursive-name-promotion-design-v1.json','recursive-name-promotion-root-design-review-v1.json','persistent-name-f1-root-source-review-v1.json','persistent-number-f2-root-source-review-v1.json','persistent-anon-f3-root-source-review-v1.json','name-promotion-memo-f4-root-source-review-v1.json','name-promotion-reader-f5-root-source-review-v1.json','name-promotion-recursion-f6-root-source-review-v1.json','name-promotion-control-f7-root-source-review-v1.json','name-promotion-control-f7-independent-source-review-v1.json','name-promotion-control-f7-linux-dependencies-v1.json','name-promotion-control-f7-linux-source-pins-v1.json','name-persistent-append-proof-repair-root-v1.json']
paths=[R/'rocq'/(n+'.v')for n in module_names]+[C/n for n in control_names]
gen=C/'evidence/name-promotion-control-f7-independent-source-v2/generated-source-snapshots'
paths += sorted(gen.glob('*.v'))
upstream=C/'evidence/native-explicit-header-census-v1/sources/conagua/ConAgua/Arena/PromoteNRef.lean';paths.append(upstream)
assert all(p.is_relative_to(R)for p in paths)
before={str(p):sha(p)for p in paths};write(E/'inputs-before.json',before)
assert before[str(R/'rocq/AguaLArenaTypedNamePersistentOps.v')]=='7c53986f3a8f471ec65aa63705cbcbf99858dfd045bfdc79306bc3c738f44349'
assert before[str(C/'name-persistent-append-proof-repair-root-v1.json')]=='e20044671cd2777da64d5a5949f243adb52a672b57d082af0df5d6435cad829a'
statements={}
for name in module_names:
 p=R/'rocq'/(name+'.v');s=p.read_text();items={}
 for m in re.finditer(r'(?m)^(Theorem|Lemma|Record|Definition|Fixpoint|Inductive)\s+(\w+)\b',s):
  candidates=[len(s)]
  proof=s.find('Proof.',m.end())
  if proof>=0:candidates.append(proof)
  nextdecl=re.search(r'(?m)^(Theorem|Lemma|Record|Definition|Fixpoint|Inductive|End)\s',s[m.end():])
  if nextdecl:candidates.append(m.end()+nextdecl.start())
  text=s[m.start():min(candidates)].strip();items[m.group(2)]={'kind':m.group(1),'statement_or_definition':text,'sha256':hashlib.sha256(text.encode()).hexdigest(),'line':s[:m.start()].count('\n')+1}
 statements[name]={'path':str(p),'sha256':before[str(p)],'declarations':items}
write(E/'source-statements.json',statements)
root=json.loads((C/'name-promotion-control-f7-root-source-review-v1.json').read_text())
for p in sorted(gen.glob('*.v')):
 label='/workspace/.proof-native/linux-generated/'+p.name
 assert before[str(p)]==root['checked_files'][label],label
historical=json.loads((C/'name-promotion-control-f7-linux-source-pins-v1.json').read_text())
assert '805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9'in json.dumps(historical)
doc=C/'NAME_PROMOTION_ACTUAL_F8_DESIGN_V1.md'
record={'schema':'name_promotion_actual_f8_source_design_v1','status':'proposed_exact_goals_and_missing_composition_bridges_before_implementation','design':{'path':str(doc),'sha256':sha(doc)},'public_initial_predicates':['NPromotionWFAt hashes st rank (eleven clauses)','NStoreNumbersFit st','NStoreStringsValid st','NameStores (nStoreGraph st) (heap state)','NameStringSlices (heap state)','PoolOK (heap state)','NamePromotionMemoPhysical (heap state) memo','NamePromotionMemoSound st memo','NLive st h','21 exact helper lookups plus two WordBases facts','actual successful invoke at finite interpreter fuel'], 'induction':'ordinary simultaneous induction on interpreter n, fully generalized context; both F7 decompositions expose nested exec k at n=S k','source_fuel':'only promote_n passes f-1 to arm; arm passes unchanged f to children; anonymous permits f=0; positive outer relation derived without wrap','pure_arm':'new transparent helper only, named portion of unchanged F6 evaluator; original-key bind remains outer','required_conclusions':['exact F6 checked computation equality','actual singleton encoded return and caller-local restoration','existing NPromotionPost including full NPromotionExtension','full final NameStores, NameStringSlices, PoolOK','physical final memo representation, distinct from semantic soundness','PoolSlKeep original actual heap to final actual heap','exact raw scratchFlag preservation'],'missing_bridges':[{'id':'B1','scope':'derive actual interner MemoFrame companions','precise_string_gap':'PersistentStringPromotion omits off-interner ConstructorFrame; rederive from retained successful bracket via string_actual_typed, combine with retained PiNStrPreparation PoolCopyFrame, clear and restore frames','public_frame_premise':False},{'id':'B2','scope':'name pure arm; prove its unfolding relation and typed semantic post from existing F6 child theorem'},{'id':'B3','scope':'concrete successful memo read, encoded tier and administrative local normalization'},{'id':'B4','scope':'package actual persistent interner context with checked overlays, logical memo soundness and derived physical memo frame'}],'both_actual_second_probe_put_branches_required':True,'recursive_callback_or_guessed_endpoint_premise':False,'final_wf_or_physical_frame_premise':False,'off_image_eleven_or_full_wf_premise':False,'fresh_second_miss_assumed':False,'anonymous_zero_source_remaining_supported':True,'future_source_versions':{'frozen_F7_PersistentOps':'805e7aaf0b864bbbebafe7e19dac2c90dfbd36c84af9e524b2be1891e8f785a9','future_current_PersistentOps':before[str(R/'rocq/AguaLArenaTypedNamePersistentOps.v')],'repair_root_sha256':before[str(C/'name-persistent-append-proof-repair-root-v1.json')],'historical_maps_edited':False,'future_complete_plan':None,'future_complete_source_pins':None},'inputs_before':{'path':str(E/'inputs-before.json'),'sha256':sha(E/'inputs-before.json')},'declaration_inventory':{'path':str(E/'source-statements.json'),'sha256':sha(E/'source-statements.json')},'input_count':len(before),'implementation_created':False,'F9_authorized':False,'new_v_files_created':False,'existing_sources_edited':False,'actual_proof_or_native_tool_executed':False,'actual_prefix_build_artifact_or_process_read':False,'actual_archive_or_lock':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
after={str(p):sha(p)for p in paths};assert after==before;write(E/'inputs-after.json',after);record['inputs_after']={'path':str(E/'inputs-after.json'),'sha256':sha(E/'inputs-after.json')};record['bound_inputs_unchanged']=True
out=C/'name-promotion-actual-f8-source-design-v1.json';write(out,record)
manifest={'schema':'name_promotion_actual_f8_design_freeze_v1','files':{str(p):sha(p)for p in sorted(E.iterdir())if p.is_file()},'record':{'path':str(out),'sha256':sha(out)},'design':{'path':str(doc),'sha256':sha(doc)},'source_design_only':True,'proof_acceptance':False,'full_port_complete':False};write(E/'manifest.json',manifest)
for p in list(E.iterdir())+[out,doc]:
 if p.is_file():p.chmod(0o444)
print(json.dumps({'record_sha256':sha(out),'doc_sha256':sha(doc),'manifest_sha256':sha(E/'manifest.json'),'input_count':len(before),'modules':len(module_names),'new_v_files':False}))
