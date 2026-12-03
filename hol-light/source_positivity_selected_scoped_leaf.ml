(* A selected constructor field gets its framed path from the original
   executed telescope, preserving its exact child occurrence set. *)
open Con_leche;;
open Source_positivity_scoped_leaf;;
open Source_positivity_selected_leaf;;
open Source_positivity_node_frames;;
open Source_positivity_derivation;;
open Source_field_checked;;
open Source_frame;;
let SOURCE_POS_SELECTED_SCOPED_J = new_recursive_definition source_pos_judgement_RECURSION
 `(!r env ctx prog dep kb e kind nf ts. source_posSelectedScopedJ r env ctx(SourcePosField prog dep kb e kind nf)ts <=> T) /\
  (!r env ctx prog base n j cur ks nds body ts. source_posSelectedScopedJ r env ctx(SourcePosTele prog base n j cur ks nds body)ts <=>
   source_whnfFrames r env /\ source_frame(base+j)cur ==>
   !i nd. source_nthOption nds i=SOME nd ==>
    ?leafDepth leaf. source_posScopedPath ctx prog(base+j+i)nd leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts) /\
  (!r env ctx prog hi us ds names holes cs ts. source_posSelectedScopedJ r env ctx(SourcePosCtors prog hi us ds names holes cs)ts <=> T) /\
  (!r env ctx prog us ds grp ts. source_posSelectedScopedJ r env ctx(SourcePosFrame prog us ds grp)ts <=> T)`;;
let SOURCE_POS_DERIV_SELECTED_SCOPED = prove
 (`!r env ctx j ts. source_posDeriv r env ctx j ts ==> source_posSelectedScopedJ r env ctx j ts`,
  MATCH_MP_TAC SOURCE_POS_DERIV_STRONG_INDUCT THEN REWRITE_TAC[SOURCE_POS_SELECTED_SCOPED_J] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];
    STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `source_frame(base+j)a /\ source_frame(base+SUC j)(source_inst1(EFVar(base+j)a)0 b)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
       REWRITE_TAC[ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]];ALL_TAC] THEN
    INDUCT_TAC THEN REWRITE_TAC[SOURCE_NTH_OPTION_CONS;ADD_CLAUSES] THENL
     [X_GEN_TAC `field:kexpr` THEN REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`base+j`;`0`;
        `a:kexpr`;`k:source_nest_kind`;`nd:kexpr`;`ts:source_pos_tree list`]SOURCE_POS_FIELD_SCOPED_LEAF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `leafDepth:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC[`leafDepth:num`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_MONO THEN EXISTS_TAC `ts:source_pos_tree list` THEN
      ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[];
      X_GEN_TAC `field:kexpr` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check(is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL[`i:num`;`field:kexpr`]) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `leafDepth:num`(X_CHOOSE_THEN `leaf:kexpr` STRIP_ASSUME_TAC)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES]) THEN
      MAP_EVERY EXISTS_TAC[`leafDepth:num`;`leaf:kexpr`] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      MATCH_MP_TAC SOURCE_POS_FIELD_LEAF_MONO THEN EXISTS_TAC `ts':source_pos_tree list` THEN
      ASM_REWRITE_TAC[MEM_APPEND] THEN MESON_TAC[]]]);;
let SOURCE_POS_SELECTED_SCOPED_LEAF = prove
 (`!r env ctx prog base n j cur ks nds body ts i nd.
   source_posDeriv r env ctx(SourcePosTele prog base n j cur ks nds body)ts /\
   source_whnfFrames r env /\ source_frame(base+j)cur /\ source_nthOption nds i=SOME nd ==>
   ?leafDepth leaf. source_posScopedPath ctx prog(base+j+i)nd leafDepth leaf /\ source_posFieldLeaf ctx prog leaf ts`,
  MESON_TAC[SOURCE_POS_DERIV_SELECTED_SCOPED;SOURCE_POS_SELECTED_SCOPED_J]);;
let source_positivity_selected_scoped_leaf_theorems=[
 "SOURCE_POS_DERIV_SELECTED_SCOPED",SOURCE_POS_DERIV_SELECTED_SCOPED;
 "SOURCE_POS_SELECTED_SCOPED_LEAF",SOURCE_POS_SELECTED_SCOPED_LEAF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SELECTED SCOPED LEAF VERIFIED] %s\n%!" name)source_positivity_selected_scoped_leaf_theorems;;
