(* A fresh container check reconstructs its executed frame and installs
   only keys whose finite root-frame derivation has just been obtained. *)
open Con_leche;;
open Source_positivity_derivation;;
open Source_positivity_cache;;
open Source_positivity_frame_derivation;;
open Source_positivity_group_prefix;;
open Source_constructor_key_support;;
open Source_nest_key_invariant;;
open Source_nested_container_run;;
let SOURCE_POS_FRESH_RUN_DERIVATION = prove
 (`!r env ctx rec prog kb n us ds np cty st out.
   LENGTH ds=np /\ source_keysAll(source_posCachedFrame r env ctx)st /\
   (!prog' d e before q. source_keysAll(source_posCachedFrame r env ctx)before /\
     rec prog' d 0 e before=INR q ==>
     source_keysAll(source_posCachedFrame r env ctx)(SND(SND q)) /\
     ?ts. source_posDeriv r env ctx(SourcePosField prog' d 0 e(FST q)(FST(SND q)))ts) /\
   source_nestContNew ctx r env rec prog kb n us ds np cty st=INR out ==>
   FST out=SourceNested(~(kb=0)) /\ source_keysAll(source_posCachedFrame r env ctx)(SND out) /\
   ?grp ts. source_nthOption grp 0=SOME(n,cty) /\ MEM n(MAP FST grp) /\
    source_posDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog ds)us ds grp)ts`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CONT_NEW_RUN] THEN STRIP_TAC THEN
  ABBREV_TAC `before=SourceNestState(source_stateKeys st)
    (APPEND(MAP(\p:kname#kexpr. SourceNestKey(FST p)us ds)grp)(source_stateActive st))(source_stateCtorNfs st)` THEN
  SUBGOAL_THEN `source_keysAll(source_posCachedFrame r env ctx)before` ASSUME_TAC THENL
   [EXPAND_TAC "before" THEN MATCH_MP_TAC SOURCE_KEYS_ALL_REKEY THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
   `source_keysAll(source_posCachedFrame r env ctx)`;
   `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
   `source_nestWalkStack ctx prog ds`;`us:klevel list`;`ds:kexpr list`;`n:kname`;`cty:kexpr`;
   `grp:(kname#kexpr)list`;`before:source_nest_state`;`st1:source_nest_state`]SOURCE_POS_FRAME_RUN_DERIVATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_KEYS_ALL] THEN MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ts:source_pos_tree list`))] THEN
  SUBGOAL_THEN `source_nthOption grp 0=SOME(n,cty) /\ MEM n(MAP FST(grp:(kname#kexpr)list))` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_GROUP_HEAD THEN MAP_EVERY EXISTS_TAC
     [`source_nestFrameMates ctx n`;`ctx:source_nest_ctx`;`source_hiAt ctx(LENGTH(source_nestWalkStack ctx prog ds))`;
      `us:klevel list`;`ds:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[FST;SND] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `source_rootParams ctx ds` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC SOURCE_POS_CACHE_ACCEPT THEN EXISTS_TAC `ts:source_pos_tree list` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `source_posDeriv r env ctx(SourcePosFrame(source_nestWalkStack ctx prog ds)us ds grp)ts` THEN
      ASM_REWRITE_TAC[SOURCE_NEST_WALK_STACK];
      MATCH_MP_TAC SOURCE_KEYS_ALL_REKEY THEN ASM_REWRITE_TAC[]];
    MAP_EVERY EXISTS_TAC[`grp:(kname#kexpr)list`;`ts:source_pos_tree list`] THEN ASM_REWRITE_TAC[]]);;
let source_positivity_fresh_derivation_theorems=["SOURCE_POS_FRESH_RUN_DERIVATION",SOURCE_POS_FRESH_RUN_DERIVATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY FRESH DERIVATION VERIFIED] %s\n%!" name)source_positivity_fresh_derivation_theorems;;
