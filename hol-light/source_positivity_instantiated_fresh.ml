(* A fresh frame check retains its exact constructor records and every
   descendant's records through active-stack restoration and key insertion. *)
open Con_leche;;
open Source_positivity_group_instances;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_group_prefix;;
open Source_positivity_instantiated_frame_run;;
open Source_positivity_recorded_frames;;
open Source_positivity_recorded_state;;
open Source_positivity_instantiated_cache;;
open Source_positivity_instantiated_cache_gate;;
open Source_nested_container_run;;
let SOURCE_POS_INST_FRESH_RUN = prove
 (`!r env ctx rec prog kb n us ds np cty ni st out.
   source_nestInstType ctx(source_hiAt ctx(LENGTH prog))(SourceNestKey n us ds)=INR(ni,cty) /\
   LENGTH ds=np /\ source_posInstRecordedCache r env ctx st /\
   (!prog' d e before q. source_posInstRecordedCache r env ctx before /\ rec prog' d 0 e before=INR q ==>
     source_posInstRecordedCache r env ctx(SND(SND q)) /\
     ?ts. source_posInstDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts /\
       source_posNodesIn r env ctx before(SND(SND q))ts) /\
   source_nestContNew ctx r env rec prog kb n us ds np cty st=INR out ==>
   FST out=SourceNested(~(kb=0)) /\ source_posInstRecordedCache r env ctx(SND out) /\
   ?grp ts. source_nthOption grp 0=SOME(n,cty) /\ MEM n(MAP FST grp) /\
    source_posInstDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog ds)us ds grp)ts /\
    source_posNodesIn r env ctx st(SND out)ts /\
    source_posFrameRecords r env ctx(source_stateCtorNfs(SND out))(source_nestWalkStack ctx prog ds)us ds grp`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW_RUN] THEN STRIP_TAC THEN
  ABBREV_TAC `before=SourceNestState(source_stateKeys st)
    (APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st)` THEN
  SUBGOAL_THEN `source_posInstRecordedCache r env ctx before` ASSUME_TAC THENL
   [EXPAND_TAC "before" THEN MATCH_MP_TAC SOURCE_POS_INST_CACHE_REKEY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posGroupInstances ctx(source_nestWalkStack ctx prog ds)us ds grp` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_INSTANCES_GROW THEN MAP_EVERY EXISTS_TAC
     [`n:kname`;`ni:num`;`cty:kexpr`;`source_nestFrameMates ctx n`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_POS_WALK_INSTANCE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`source_posInstRecordedCache r env ctx`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `source_nestWalkStack ctx prog ds`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`cty:kexpr`;
   `grp:(kname#kexpr)list`;`before:source_nest_state`;`st1:source_nest_state`]SOURCE_POS_INST_FRAME_RUN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MESON_TAC[SOURCE_POS_INST_CACHE_GROW];
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ts:source_pos_tree list` STRIP_ASSUME_TAC))] THEN
  SUBGOAL_THEN `source_nthOption grp 0=SOME(n,cty) /\ MEM n(MAP FST(grp:(kname#kexpr)list))` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_HEAD THEN MAP_EVERY EXISTS_TAC
     [`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_posNodesIn r env ctx st st1 ts` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_NODES_IN_LEFT THEN EXISTS_TAC `before:source_nest_state` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "before" THEN REWRITE_TAC[SOURCE_STATECTORNFS];ALL_TAC] THEN
  SUBGOAL_THEN `source_posTreeRecords r env ctx(source_stateCtorNfs st1)ts` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_NODES_IN];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST;SND] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `source_rootParams ctx ds` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SOURCE_POS_INST_CACHE_ACCEPT THEN EXISTS_TAC `ts:source_pos_tree list` THEN ASM_REWRITE_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NEST_WALK_STACK;ASSUME `source_rootParams ctx ds`]) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SOURCE_POS_INST_CACHE_REKEY THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[SOURCE_STATECTORNFS] THEN
    MATCH_MP_TAC SOURCE_POS_NODES_IN_GROW THEN EXISTS_TAC `st1:source_nest_state` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `[]:source_nest_ctor_nf list` THEN REWRITE_TAC[SOURCE_STATECTORNFS;APPEND_NIL]]);;
let source_positivity_instantiated_fresh_theorems=["SOURCE_POS_INST_FRESH_RUN",SOURCE_POS_INST_FRESH_RUN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED FRESH VERIFIED] %s\n%!" name)source_positivity_instantiated_fresh_theorems;;
