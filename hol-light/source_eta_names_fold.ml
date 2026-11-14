(* Every accepted source declaration fold retains all eta constructor references. *)
open Con_leche;;
open Source_eta_names_values;;
open Source_eta_names_block;;
let SOURCE_AXIOM_STAGE_ETA_NAMES = prove
 (`!r env cv out. source_etaNames env env /\ source_checkAxiomStage r env cv=INR out ==> source_etaNames out out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_AXIOM_AFTER_ETA_NAMES]);;
let SOURCE_NATIVE_STAGE_ETA_NAMES = prove
 (`!r pins env cv value hint out. source_etaNames env env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_etaNames out out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_DEFINITION_ETA_NAMES]);;
let SOURCE_OPAQUE_STAGE_ETA_NAMES = prove
 (`!r env cv value out. source_etaNames env env /\ source_checkOpaqueStage r env cv value=INR out ==> source_etaNames out out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_OPAQUE_ETA_NAMES]);;
let SOURCE_QUOTIENT_STAGE_ETA_NAMES = prove
 (`!env kind cv out. source_etaNames env env /\ source_checkQuotient env kind cv=INR out ==> source_etaNames out out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_ETA_NAMES]);;
let SOURCE_FULL_INDUCTIVE_ETA_NAMES = prove
 (`!r fe block np out. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_ETA_NAMES_SET_CONSTS;SOURCE_BASIS_ETA_NAMES;SOURCE_GENERAL_BLOCK_ETA_NAMES]);;
let SOURCE_FULL_DECL_ETA_NAMES = prove
 (`!d r pins fe out. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FULL_ETA_NAMES_SET_CONSTS] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_STAGE_ETA_NAMES];ASM_MESON_TAC[SOURCE_NATIVE_STAGE_ETA_NAMES];
    ASM_MESON_TAC[SOURCE_THEOREM_ETA_NAMES;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_ETA_NAMES];
    ASM_MESON_TAC[SOURCE_BASIS_ETA_NAMES];ASM_MESON_TAC[SOURCE_FULL_INDUCTIVE_ETA_NAMES];ASM_MESON_TAC[SOURCE_QUOTIENT_STAGE_ETA_NAMES]]);;
let SOURCE_FULL_FOLD_ETA_NAMES = prove
 (`!ds r pins fe out. source_etaNames(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_FULL_DECL_ETA_NAMES]);;
let SOURCE_FULL_EMPTY_ETA_NAMES = prove
 (`source_etaNames(source_flattenEnv source_fullEmpty)(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;
    SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;GSYM ENV_EMPTY;SOURCE_ETA_NAMES_EMPTY]);;
let SOURCE_ACCEPTED_FOLD_ETA_NAMES = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_etaNames(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_ETA_NAMES;SOURCE_FULL_EMPTY_ETA_NAMES]);;
let source_eta_names_fold_theorems=[
 "SOURCE_AXIOM_STAGE_ETA_NAMES",SOURCE_AXIOM_STAGE_ETA_NAMES;
 "SOURCE_NATIVE_STAGE_ETA_NAMES",SOURCE_NATIVE_STAGE_ETA_NAMES;
 "SOURCE_OPAQUE_STAGE_ETA_NAMES",SOURCE_OPAQUE_STAGE_ETA_NAMES;
 "SOURCE_QUOTIENT_STAGE_ETA_NAMES",SOURCE_QUOTIENT_STAGE_ETA_NAMES;
 "SOURCE_FULL_INDUCTIVE_ETA_NAMES",SOURCE_FULL_INDUCTIVE_ETA_NAMES;
 "SOURCE_FULL_DECL_ETA_NAMES",SOURCE_FULL_DECL_ETA_NAMES;
 "SOURCE_FULL_FOLD_ETA_NAMES",SOURCE_FULL_FOLD_ETA_NAMES;
 "SOURCE_FULL_EMPTY_ETA_NAMES",SOURCE_FULL_EMPTY_ETA_NAMES;
 "SOURCE_ACCEPTED_FOLD_ETA_NAMES",SOURCE_ACCEPTED_FOLD_ETA_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ETA NAMES FOLD VERIFIED] %s\n%!" name)source_eta_names_fold_theorems;;
