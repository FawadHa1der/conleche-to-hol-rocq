(* Actual unrestricted declaration folds retain the generated eta lookup
   evidence, discharging the installed-head support service. *)
open Con_leche;;
open Source_resolution_eta_values;;
let SOURCE_AXIOM_STAGE_STORED_ETA = prove
 (`!r env cv out. source_storedEtaGuards env env /\ source_checkAxiomStage r env cv=INR out ==> source_storedEtaGuards out out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_AXIOM_AFTER_STORED_ETA]);;
let SOURCE_NATIVE_STAGE_STORED_ETA = prove
 (`!r pins env cv value hint out. source_storedEtaGuards env env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_storedEtaGuards out out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_DEFINITION_STORED_ETA]);;
let SOURCE_OPAQUE_STAGE_STORED_ETA = prove
 (`!r env cv value out. source_storedEtaGuards env env /\ source_checkOpaqueStage r env cv value=INR out ==> source_storedEtaGuards out out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_OPAQUE_STORED_ETA]);;
let SOURCE_QUOTIENT_STAGE_STORED_ETA = prove
 (`!env kind cv out. source_storedEtaGuards env env /\ source_checkQuotient env kind cv=INR out ==> source_storedEtaGuards out out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_STORED_ETA]);;
let SOURCE_FULL_INDUCTIVE_STORED_ETA = prove
 (`!r fe block np out. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_storedEtaGuards(source_flattenEnv out)(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_ETA_SET_CONSTS;SOURCE_BASIS_STORED_ETA;SOURCE_GENERAL_BLOCK_STORED_ETA]);;
let SOURCE_FULL_DECL_STORED_ETA = prove
 (`!d r pins fe out. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_storedEtaGuards(source_flattenEnv out)(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FULL_ETA_SET_CONSTS] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_STAGE_STORED_ETA];ASM_MESON_TAC[SOURCE_NATIVE_STAGE_STORED_ETA];
    ASM_MESON_TAC[SOURCE_THEOREM_STORED_ETA;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_STORED_ETA];
    ASM_MESON_TAC[SOURCE_BASIS_STORED_ETA];ASM_MESON_TAC[SOURCE_FULL_INDUCTIVE_STORED_ETA];ASM_MESON_TAC[SOURCE_QUOTIENT_STAGE_STORED_ETA]]);;
let SOURCE_FULL_FOLD_STORED_ETA = prove
 (`!ds r pins fe out. source_storedEtaGuards(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_storedEtaGuards(source_flattenEnv out)(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_FULL_DECL_STORED_ETA]);;
let SOURCE_FULL_EMPTY_STORED_ETA = prove
 (`source_storedEtaGuards(source_flattenEnv source_fullEmpty)(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_STORED_ETA_GUARDS;SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;env_consts;ALL]);;
let SOURCE_ACCEPTED_FOLD_STORED_ETA = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_storedEtaGuards(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_STORED_ETA;SOURCE_FULL_EMPTY_STORED_ETA]);;
let SOURCE_ACCEPTED_FOLD_INSTALLED_HEADS = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_resolutionInstalledHeads(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_ETA;SOURCE_STORED_ETA_INSTALLED_HEADS]);;
let source_resolution_eta_fold_theorems=[
 "SOURCE_AXIOM_STAGE_STORED_ETA",SOURCE_AXIOM_STAGE_STORED_ETA;
 "SOURCE_NATIVE_STAGE_STORED_ETA",SOURCE_NATIVE_STAGE_STORED_ETA;
 "SOURCE_OPAQUE_STAGE_STORED_ETA",SOURCE_OPAQUE_STAGE_STORED_ETA;
 "SOURCE_QUOTIENT_STAGE_STORED_ETA",SOURCE_QUOTIENT_STAGE_STORED_ETA;
 "SOURCE_FULL_INDUCTIVE_STORED_ETA",SOURCE_FULL_INDUCTIVE_STORED_ETA;
 "SOURCE_FULL_DECL_STORED_ETA",SOURCE_FULL_DECL_STORED_ETA;
 "SOURCE_FULL_FOLD_STORED_ETA",SOURCE_FULL_FOLD_STORED_ETA;
 "SOURCE_FULL_EMPTY_STORED_ETA",SOURCE_FULL_EMPTY_STORED_ETA;
 "SOURCE_ACCEPTED_FOLD_STORED_ETA",SOURCE_ACCEPTED_FOLD_STORED_ETA;
 "SOURCE_ACCEPTED_FOLD_INSTALLED_HEADS",SOURCE_ACCEPTED_FOLD_INSTALLED_HEADS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION ETA FOLD VERIFIED] %s\n%!" name)source_resolution_eta_fold_theorems;;
