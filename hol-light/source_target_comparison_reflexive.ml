(* The checker's syntactic fast path proves self-comparison directly;
   no completeness or reflexivity assumption about recursive calls is used. *)
open Con_leche;;
open Level_compare;;
open Source_target_params;;
open Source_target_comparison_erasure;;
let SOURCE_TARGET_LEVELS_REFL = prove
 (`!us. uc_equivList us us=SOME T`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[UC_EQUIVLIST;UC_EQUIVLIST_HEAD;UC_EQUIV;UC_AND]);;
let SOURCE_TARGET_PARAMS_REFL = prove
 (`!xs r env d absM pfvs.
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=LENGTH pfvs)xs ==>
   source_targetParamsDefEq r env d absM pfvs xs xs=INR T`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;SOURCE_TARGET_PARAMS_DEFEQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[LET_DEF;LET_END_DEF] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_TARGET_CLASS_REFL = prove
 (`!r env p tys pfvs us ds.
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=LENGTH pfvs)ds ==>
   source_targetClassMatch r env p tys pfvs us ds us ds=INR T`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_TARGET_CLASS_MATCH;SOURCE_TARGET_LEVELS_REFL] THEN
  MATCH_MP_TAC SOURCE_TARGET_PARAMS_REFL THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_TARGET_CLASS_ERASED_REFL = prove
 (`!r env p tys pfvs us ds es.
   ALL(\a. source_bvarBound a=0 /\ source_fvarRange a<=LENGTH pfvs)ds /\
   MAP source_eraseFVarTys es=MAP source_eraseFVarTys ds ==>
   source_targetClassMatch r env p tys pfvs us ds us es=INR T`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`tys:kexpr list`;`pfvs:kexpr list`;
   `us:klevel list`;`ds:kexpr list`;`us:klevel list`;`es:kexpr list`;`ds:kexpr list`]SOURCE_TARGET_CLASS_ERASED_RIGHT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SOURCE_TARGET_CLASS_REFL THEN FIRST_ASSUM ACCEPT_TAC);;
let source_target_comparison_reflexive_theorems=[
 "SOURCE_TARGET_LEVELS_REFL",SOURCE_TARGET_LEVELS_REFL;
 "SOURCE_TARGET_PARAMS_REFL",SOURCE_TARGET_PARAMS_REFL;
 "SOURCE_TARGET_CLASS_REFL",SOURCE_TARGET_CLASS_REFL;
 "SOURCE_TARGET_CLASS_ERASED_REFL",SOURCE_TARGET_CLASS_ERASED_REFL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TARGET COMPARISON REFLEXIVE VERIFIED] %s\n%!" name)source_target_comparison_reflexive_theorems;;
