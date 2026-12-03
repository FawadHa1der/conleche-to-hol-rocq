(* Complete actual declaration folds preserve non-propositional guards.
   This is derived from execution, with no semantic service assumption. *)
open Con_leche;;
open Source_axiom_stage;;
open Source_declaration_checks;;
open Source_lambda;;
open Source_nat_definition_stage;;
open Source_nat_structural;;
open Source_quotient_stage;;
open Source_table_records;;
open Source_trust_stage;;
open Source_sort_capability_state;;
open Source_sort_capability_install;;
open Source_full_dispatch;;
let SOURCE_SORT_GUARD_DEFN = prove
 (`!r env cv value hint out. source_sortGuardState env /\ source_checkDefnVal r env cv value hint=INR out ==>
   source_sortGuardState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let SOURCE_SORT_GUARD_OPAQUE = prove
 (`!r env cv value out. source_sortGuardState env /\ source_checkOpaqueVal r env cv value=INR out ==>
   source_sortGuardState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let SOURCE_SORT_GUARD_THEOREM = prove
 (`!r env cv value out. source_sortGuardState env /\ source_checkThmVal r env cv value=INR out ==>
   source_sortGuardState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let SOURCE_SORT_AXIOM_AFTER_CAPABILITY = prove
 (`!r env cv out. source_sortGuardState env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_sortGuardState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SORT_GUARD_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SORT_OTHER]);;
let SOURCE_SORT_AXIOM_CAPABILITY = prove
 (`!r env cv out. source_sortGuardState env /\ source_checkAxiomStage r env cv=INR out ==> source_sortGuardState out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_SORT_AXIOM_AFTER_CAPABILITY]);;
let SOURCE_SORT_NATIVE_CAPABILITY = prove
 (`!r pins env cv value hint out. source_sortGuardState env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_sortGuardState out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_SORT_GUARD_DEFN]);;
let SOURCE_SORT_OPAQUE_CAPABILITY = prove
 (`!r env cv value out. source_sortGuardState env /\ source_checkOpaqueStage r env cv value=INR out ==> source_sortGuardState out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_SORT_GUARD_OPAQUE]);;
let SOURCE_SORT_QUOTIENT_CAPABILITY = prove
 (`!env kind cv out. source_sortGuardState env /\ source_checkQuotient env kind cv=INR out ==> source_sortGuardState out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_SORT_GUARD_BASIS]);;
let SOURCE_SORT_FULL_INDUCTIVE_CAPABILITY = prove
 (`!r fe block np out. source_sortGuardState(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_sortGuardState(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_SORT_GUARD_FULL_SET_CONSTS;SOURCE_SORT_GUARD_BASIS;SOURCE_SORT_GUARD_GENERAL_BLOCK]);;
let SOURCE_SORT_FULL_DECL_CAPABILITY = prove
 (`!d r pins fe out. source_sortGuardState(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_sortGuardState(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_SORT_GUARD_FULL_SET_CONSTS] THENL
  [ASM_MESON_TAC[SOURCE_SORT_AXIOM_CAPABILITY];ASM_MESON_TAC[SOURCE_SORT_NATIVE_CAPABILITY];
   ASM_MESON_TAC[SOURCE_SORT_GUARD_THEOREM;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_SORT_OPAQUE_CAPABILITY];
   ASM_MESON_TAC[SOURCE_SORT_GUARD_BASIS];ASM_MESON_TAC[SOURCE_SORT_FULL_INDUCTIVE_CAPABILITY];ASM_MESON_TAC[SOURCE_SORT_QUOTIENT_CAPABILITY]]);;
let SOURCE_SORT_FULL_FOLD_CAPABILITY = prove
 (`!ds r pins fe out. source_sortGuardState(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_sortGuardState(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_SORT_FULL_DECL_CAPABILITY]);;
let SOURCE_SORT_FULL_EMPTY_CAPABILITY = prove
 (`source_sortGuardState(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_SORT_GUARD_STATE;ENV_FIND;SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;
   env_consts;find_const;distinctness "option"]);;
let SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==> source_sortGuardState(source_flattenEnv out)`,
  MESON_TAC[SOURCE_SORT_FULL_FOLD_CAPABILITY;SOURCE_SORT_FULL_EMPTY_CAPABILITY]);;
let SOURCE_ACCEPTED_SORT_CAPABILITY = prove
 (`!ds r pins out name cv caps us phi. source_checkFullFold r pins source_fullEmpty ds=INR out /\
   Env_find(source_flattenEnv out)name=SOME(CIIndAll cv caps) /\
   source_capsNeverZero(cv_lparams cv)us caps /\ LENGTH(cv_lparams cv)=LENGTH us ==>
   ~(Level_eval(Level_substFn phi(cv_lparams cv)us)(source_formerSort cv)=0)`,
  MESON_TAC[SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY;SOURCE_SORT_GUARD_LOOKUP]);;
let source_sort_capability_fold_theorems=[
 "SOURCE_SORT_GUARD_DEFN",SOURCE_SORT_GUARD_DEFN;
 "SOURCE_SORT_GUARD_OPAQUE",SOURCE_SORT_GUARD_OPAQUE;
 "SOURCE_SORT_GUARD_THEOREM",SOURCE_SORT_GUARD_THEOREM;
 "SOURCE_SORT_AXIOM_AFTER_CAPABILITY",SOURCE_SORT_AXIOM_AFTER_CAPABILITY;
 "SOURCE_SORT_AXIOM_CAPABILITY",SOURCE_SORT_AXIOM_CAPABILITY;
 "SOURCE_SORT_NATIVE_CAPABILITY",SOURCE_SORT_NATIVE_CAPABILITY;
 "SOURCE_SORT_OPAQUE_CAPABILITY",SOURCE_SORT_OPAQUE_CAPABILITY;
 "SOURCE_SORT_QUOTIENT_CAPABILITY",SOURCE_SORT_QUOTIENT_CAPABILITY;
 "SOURCE_SORT_FULL_INDUCTIVE_CAPABILITY",SOURCE_SORT_FULL_INDUCTIVE_CAPABILITY;
 "SOURCE_SORT_FULL_DECL_CAPABILITY",SOURCE_SORT_FULL_DECL_CAPABILITY;
 "SOURCE_SORT_FULL_FOLD_CAPABILITY",SOURCE_SORT_FULL_FOLD_CAPABILITY;
 "SOURCE_SORT_FULL_EMPTY_CAPABILITY",SOURCE_SORT_FULL_EMPTY_CAPABILITY;
 "SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY",SOURCE_SORT_ACCEPTED_FOLD_CAPABILITY;
 "SOURCE_ACCEPTED_SORT_CAPABILITY",SOURCE_ACCEPTED_SORT_CAPABILITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SORT CAPABILITY FOLD VERIFIED] %s\n%!" name)source_sort_capability_fold_theorems;;
