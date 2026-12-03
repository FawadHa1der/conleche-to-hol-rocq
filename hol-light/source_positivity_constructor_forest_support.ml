(* Actual constructor forests retain their root-name support and positive
   container queries before they are concatenated with outside seed trees. *)
open Con_leche;;
open Source_positivity_certified_support;;
open Source_positivity_derivation_resolution;;
open Source_positivity_resolution_inputs;;
open Source_positivity_container_positive;;
open Source_positivity_instantiated_derivation;;
open Source_positivity_forest_members;;
open Source_nest_frames;;
open Source_block_shape;;
let SOURCE_POS_CONSTRUCTOR_ROOT_SUPPORT = prove
 (`!r env ctx holes cs ts.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\
   ALL(\ca. source_constsResolve env(cv_type(FST ca)))cs /\
   source_posInstDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts ==>
   ALL(source_posKeyResolved env)ts /\ ALL(source_posPositiveContainerKey ctx)ts`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_posKeyResolved env)(source_posForest ts)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs`;
     `ts:source_pos_tree list`]SOURCE_POS_INST_DERIV_KEYS_RESOLVED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[SOURCE_POS_INPUT_RESOLVED] THEN
      MP_TAC(ASSUME `ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes)`) THEN
      REWRITE_TAC[ALL_APPEND] THEN ASM_MESON_TAC[];DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_posPositiveContainerKey ctx)(source_posForest ts)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
     `SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs`;
     `ts:source_pos_tree list`]SOURCE_POS_DERIV_POSITIVE_CONTAINER_KEYS) THEN
    ANTS_TAC THENL [MATCH_MP_TAC SOURCE_POS_INST_DERIV_FORGET THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  CONJ_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `t:source_pos_tree` THEN DISCH_TAC THEN
  ASM_MESON_TAC[ALL_MEM;SOURCE_POS_FOREST_ROOT]);;
let SOURCE_POS_CONSTRUCTOR_FORESTS_SUPPORT = prove
 (`!css r env ctx holes forests.
   source_resolutionCalls env env r /\ source_storedResolved env env /\ source_ctxFind ctx=Env_find env /\
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\ca. source_constsResolve env(cv_type(FST ca))))css /\
   ALL2(\cs ts. source_posInstDeriv r env ctx(SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))
     (source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests ==>
   ALL(source_posKeyResolved env)(source_flat forests) /\
   ALL(source_posPositiveContainerKey ctx)(source_flat forests)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
    REWRITE_TAC[ALL2;SOURCE_FLAT;ALL];ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `forests:(source_pos_tree list)list`(cases "list")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `ts:source_pos_tree list`(X_CHOOSE_THEN `tss:(source_pos_tree list)list` SUBST1_TAC))) THEN
  REWRITE_TAC[ALL2;ALL;SOURCE_FLAT;ALL_APPEND] THEN STRIP_TAC THEN
  REMOVE_THEN "IH"(MP_TAC o SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `tss:(source_pos_tree list)list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_APPEND];STRIP_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `h:(constant_val#num)list`;`ts:source_pos_tree list`]SOURCE_POS_CONSTRUCTOR_ROOT_SUPPORT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ALL_APPEND];STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_positivity_constructor_forest_support_theorems=[
 "SOURCE_POS_CONSTRUCTOR_ROOT_SUPPORT",SOURCE_POS_CONSTRUCTOR_ROOT_SUPPORT;
 "SOURCE_POS_CONSTRUCTOR_FORESTS_SUPPORT",SOURCE_POS_CONSTRUCTOR_FORESTS_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY CONSTRUCTOR FOREST SUPPORT VERIFIED] %s\n%!" name)source_positivity_constructor_forest_support_theorems;;
