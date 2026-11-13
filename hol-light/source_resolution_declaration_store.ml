(* Stored reference closure follows actual declaration acceptance, including
   general blocks, native certificate gates and basis prerequisites. *)
open Con_leche;;
open Source_resolution_basis_store;;
let SOURCE_AXIOM_AFTER_STORED_RESOLVED = prove
 (`!r env cv out. source_storedResolved env env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_storedResolved out out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_STORED_RESOLVED_EXTEND THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CHECKED_AXIOM_RESOLVED]);;
let SOURCE_AXIOM_STAGE_STORED_RESOLVED = prove
 (`!r env cv out. source_storedResolved env env /\ source_checkAxiomStage r env cv=INR out ==> source_storedResolved out out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_AXIOM_AFTER_STORED_RESOLVED]);;
let SOURCE_NATIVE_STAGE_STORED_RESOLVED = prove
 (`!r pins env cv value hint out. source_storedResolved env env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_storedResolved out out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_DEFINITION_STORED_RESOLVED]);;
let SOURCE_OPAQUE_STAGE_STORED_RESOLVED = prove
 (`!r env cv value out. source_storedResolved env env /\ source_checkOpaqueStage r env cv value=INR out ==> source_storedResolved out out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_OPAQUE_STORED_RESOLVED]);;
let SOURCE_QUOTIENT_STAGE_STORED_RESOLVED = prove
 (`!env kind cv out. source_storedResolved env env /\ source_checkQuotient env kind cv=INR out ==> source_storedResolved out out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_STORED_RESOLVED]);;
let SOURCE_FULL_INDUCTIVE_STORED_RESOLVED = prove
 (`!r fe block np out. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_STORED_SET_CONSTS;SOURCE_BASIS_STORED_RESOLVED;SOURCE_GENERAL_BLOCK_STORED_RESOLVED]);;
let SOURCE_FULL_DECL_STORED_RESOLVED = prove
 (`!d r pins fe out. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FULL_STORED_SET_CONSTS] THENL
   [ASM_MESON_TAC[SOURCE_AXIOM_STAGE_STORED_RESOLVED];ASM_MESON_TAC[SOURCE_NATIVE_STAGE_STORED_RESOLVED];
    ASM_MESON_TAC[SOURCE_THEOREM_STORED_RESOLVED;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_OPAQUE_STAGE_STORED_RESOLVED];
    ASM_MESON_TAC[SOURCE_BASIS_STORED_RESOLVED];ASM_MESON_TAC[SOURCE_FULL_INDUCTIVE_STORED_RESOLVED];ASM_MESON_TAC[SOURCE_QUOTIENT_STAGE_STORED_RESOLVED]]);;
let SOURCE_FULL_FOLD_STORED_RESOLVED = prove
 (`!ds r pins fe out. source_storedResolved(source_flattenEnv fe)(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_FULL_DECL_STORED_RESOLVED]);;
let SOURCE_FULL_EMPTY_STORED_RESOLVED = prove
 (`source_storedResolved(source_flattenEnv source_fullEmpty)(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_STORED_RESOLVED;SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;env_consts;ALL]);;
let SOURCE_ACCEPTED_FOLD_STORED_RESOLVED = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_storedResolved(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_STORED_RESOLVED;SOURCE_FULL_EMPTY_STORED_RESOLVED]);;
let SOURCE_ACCEPTED_FOLD_RESOLUTION_SERVICES = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_resolutionTypes(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionValues(source_flattenEnv out)(source_flattenEnv out) /\
   source_resolutionRules(source_flattenEnv out)(source_flattenEnv out)`,
  MESON_TAC[SOURCE_ACCEPTED_FOLD_STORED_RESOLVED;SOURCE_STORED_RESOLVED_SERVICES]);;
let source_resolution_declaration_store_theorems=[
 "SOURCE_AXIOM_AFTER_STORED_RESOLVED",SOURCE_AXIOM_AFTER_STORED_RESOLVED;
 "SOURCE_AXIOM_STAGE_STORED_RESOLVED",SOURCE_AXIOM_STAGE_STORED_RESOLVED;
 "SOURCE_NATIVE_STAGE_STORED_RESOLVED",SOURCE_NATIVE_STAGE_STORED_RESOLVED;
 "SOURCE_OPAQUE_STAGE_STORED_RESOLVED",SOURCE_OPAQUE_STAGE_STORED_RESOLVED;
 "SOURCE_QUOTIENT_STAGE_STORED_RESOLVED",SOURCE_QUOTIENT_STAGE_STORED_RESOLVED;
 "SOURCE_FULL_INDUCTIVE_STORED_RESOLVED",SOURCE_FULL_INDUCTIVE_STORED_RESOLVED;
 "SOURCE_FULL_DECL_STORED_RESOLVED",SOURCE_FULL_DECL_STORED_RESOLVED;
 "SOURCE_FULL_FOLD_STORED_RESOLVED",SOURCE_FULL_FOLD_STORED_RESOLVED;
 "SOURCE_FULL_EMPTY_STORED_RESOLVED",SOURCE_FULL_EMPTY_STORED_RESOLVED;
 "SOURCE_ACCEPTED_FOLD_STORED_RESOLVED",SOURCE_ACCEPTED_FOLD_STORED_RESOLVED;
 "SOURCE_ACCEPTED_FOLD_RESOLUTION_SERVICES",SOURCE_ACCEPTED_FOLD_RESOLUTION_SERVICES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION DECLARATION STORE VERIFIED] %s\n%!" name)source_resolution_declaration_store_theorems;;
