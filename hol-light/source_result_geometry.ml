(* Ordinary source stages retain projection tables and constant presence. *)
open Con_leche;;
open Source_declaration_checks;;
open Source_basis_stage;;
open Source_quotient_stage;;
open Source_axiom_stage;;
open Source_nat_structural;;
open Source_nat_definition_stage;;
open Source_trust_stage;;
open Source_block_retention;;
let SOURCE_BASIS_INSTALLED_GEOMETRY = prove
 (`!ds env. env_tables(source_basisInstalled ds env)=env_tables env /\
   source_presentGrowth env(source_basisInstalled ds env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_BASIS_INSTALLED;SOURCE_PRESENT_REFL] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[n_add;env_tables];
    ASM_MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_PRESENT_CONS;n_add]]);;
let SOURCE_BASIS_RESULT_GEOMETRY = prove
 (`!env kind out. source_checkBasis env kind=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_BASIS_RUN] THEN MESON_TAC[SOURCE_BASIS_INSTALLED_GEOMETRY]);;
let SOURCE_QUOTIENT_RESULT_GEOMETRY = prove
 (`!env kind cv out. source_checkQuotient env kind cv=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_RESULT_GEOMETRY;SOURCE_PRESENT_REFL]);;
let SOURCE_AXIOM_AFTER_GEOMETRY = prove
 (`!env cv out. source_checkAxiomAfter env cv=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN MESON_TAC[SOURCE_PRESENT_REFL;SOURCE_PRESENT_CONS;env_tables]);;
let SOURCE_AXIOM_RESULT_GEOMETRY = prove
 (`!r env cv out. source_checkAxiomStage r env cv=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN
  MESON_TAC[SOURCE_PRESENT_REFL;SOURCE_AXIOM_AFTER_GEOMETRY]);;
let SOURCE_DEFN_RESULT_GEOMETRY = prove
 (`!r pins env cv value hint out. source_checkDefnNative r pins env cv value hint=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN;SOURCE_CHECK_DEFN_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[env_tables;SOURCE_PRESENT_CONS]);;
let SOURCE_OPAQUE_RESULT_GEOMETRY = prove
 (`!r env cv value out. source_checkOpaqueStage r env cv value=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_CHECK_OPAQUE_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[env_tables;SOURCE_PRESENT_CONS]);;
let SOURCE_THM_RESULT_GEOMETRY = prove
 (`!r env cv value out. source_checkThmVal r env cv value=INR out ==>
   env_tables out=env_tables env /\ source_presentGrowth env out`,
  REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[env_tables;SOURCE_PRESENT_CONS]);;
let source_result_geometry_theorems = [
 "SOURCE_BASIS_INSTALLED_GEOMETRY",SOURCE_BASIS_INSTALLED_GEOMETRY;
 "SOURCE_BASIS_RESULT_GEOMETRY",SOURCE_BASIS_RESULT_GEOMETRY;
 "SOURCE_QUOTIENT_RESULT_GEOMETRY",SOURCE_QUOTIENT_RESULT_GEOMETRY;
 "SOURCE_AXIOM_AFTER_GEOMETRY",SOURCE_AXIOM_AFTER_GEOMETRY;
 "SOURCE_AXIOM_RESULT_GEOMETRY",SOURCE_AXIOM_RESULT_GEOMETRY;
 "SOURCE_DEFN_RESULT_GEOMETRY",SOURCE_DEFN_RESULT_GEOMETRY;
 "SOURCE_OPAQUE_RESULT_GEOMETRY",SOURCE_OPAQUE_RESULT_GEOMETRY;
 "SOURCE_THM_RESULT_GEOMETRY",SOURCE_THM_RESULT_GEOMETRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESULT GEOMETRY VERIFIED] %s\n%!" name)source_result_geometry_theorems;;
