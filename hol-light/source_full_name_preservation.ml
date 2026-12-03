(* All seven source declaration branches preserve name uniqueness, with
   no fixed fuel and no semantic assumptions about the calls record. *)
open Con_leche;;
open Source_raw_name_folds;;
open Source_raw_block_names;;
open Source_full_dispatch;;
open Source_declaration_checks;;
open Source_axiom_stage;;
open Source_quotient_stage;;
open Source_basis_stage;;
open Source_nat_definition_stage;;
open Source_nat_structural;;
open Source_trust_stage;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
let SOURCE_RAW_NAMES_QUOTIENT = prove
 (`!env kind cv out. source_rawNamesUnique env /\ source_checkQuotient env kind cv=INR out ==>
   source_rawNamesUnique out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_RAW_NAMES_BASIS_RUN]);;
let SOURCE_RAW_NAMES_AXIOM = prove
 (`!r env cv out. source_rawNamesUnique env /\ source_checkAxiomStage r env cv=INR out ==>
   source_rawNamesUnique out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_AXIOM_AFTER_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN
  MESON_TAC[SOURCE_RAW_NAMES_CHECKED_CONS;ci_name;toConstantVal]);;
let SOURCE_RAW_NAMES_DEFINITION = prove
 (`!r pins env cv value hint out. source_rawNamesUnique env /\
   source_checkDefnNative r pins env cv value hint=INR out ==> source_rawNamesUnique out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN;SOURCE_CHECK_DEFN_RUN] THEN
  MESON_TAC[SOURCE_RAW_NAMES_CHECKED_CONS;ci_name;toConstantVal]);;
let SOURCE_RAW_NAMES_THEOREM = prove
 (`!r env cv value out. source_rawNamesUnique env /\ source_checkConstantVal r env cv=INR T /\
   source_checkThmVal r env cv value=INR out ==> source_rawNamesUnique out`,
  REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN
  MESON_TAC[SOURCE_RAW_NAMES_CHECKED_CONS;ci_name;toConstantVal]);;
let SOURCE_RAW_NAMES_OPAQUE = prove
 (`!r env cv value out. source_rawNamesUnique env /\ source_checkOpaqueStage r env cv value=INR out ==>
   source_rawNamesUnique out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_CHECK_OPAQUE_RUN] THEN
  MESON_TAC[SOURCE_RAW_NAMES_CHECKED_CONS;ci_name;toConstantVal]);;
let SOURCE_FULL_NAMES_UNIQUE = new_definition
 `source_fullNamesUnique fe <=> source_nameNodup(MAP ci_name(source_fullConsts fe))`;;
let SOURCE_FULL_NAMES_FLATTEN = prove
 (`!fe. source_fullNamesUnique fe <=> source_rawNamesUnique(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_FULL_NAMES_UNIQUE;SOURCE_RAW_NAMES_UNIQUE;SOURCE_FLATTEN_ENV;env_consts]);;
let SOURCE_FULL_NAMES_SET_CONSTS = prove
 (`!env fe. source_fullNamesUnique(source_fullSetConsts(env_consts env)fe) <=> source_rawNamesUnique env`,
  REWRITE_TAC[SOURCE_FULL_NAMES_UNIQUE;SOURCE_RAW_NAMES_UNIQUE;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS]);;
let SOURCE_FULL_NAMES_LIFT = prove
 (`!fe result out. source_fullLift fe result=INR out /\
   (!env. result=INR env ==> source_rawNamesUnique env) ==> source_fullNamesUnique out`,
  REWRITE_TAC[SOURCE_FULL_LIFT_SUCCESS] THEN MESON_TAC[SOURCE_FULL_NAMES_SET_CONSTS]);;
let SOURCE_FULL_NAMES_INDUCTIVE = prove
 (`!r fe block np out. source_fullNamesUnique fe /\ source_checkFullInductive r fe block np=INR out ==>
   source_fullNamesUnique out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN
  MESON_TAC[SOURCE_FULL_NAMES_LIFT;SOURCE_FULL_NAMES_FLATTEN;SOURCE_RAW_NAMES_BASIS_RUN;SOURCE_RAW_NAMES_BLOCK]);;
let SOURCE_FULL_NAMES_DECLARATION = prove
 (`!decl r pins fe out. source_fullNamesUnique fe /\ source_checkFullDecl r pins fe decl=INR out ==>
   source_fullNamesUnique out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_NAMES_FLATTEN;SOURCE_FULL_NAMES_SET_CONSTS;SOURCE_FULL_NAMES_INDUCTIVE;
    SOURCE_RAW_NAMES_AXIOM;SOURCE_RAW_NAMES_DEFINITION;SOURCE_RAW_NAMES_THEOREM;
    SOURCE_RAW_NAMES_OPAQUE;SOURCE_RAW_NAMES_BASIS_RUN;SOURCE_RAW_NAMES_QUOTIENT;SOURCE_CHECK_CONSTANT_UNIT]);;
let source_full_name_preservation_theorems=[
 "SOURCE_RAW_NAMES_QUOTIENT",SOURCE_RAW_NAMES_QUOTIENT;
 "SOURCE_RAW_NAMES_AXIOM",SOURCE_RAW_NAMES_AXIOM;
 "SOURCE_RAW_NAMES_DEFINITION",SOURCE_RAW_NAMES_DEFINITION;
 "SOURCE_RAW_NAMES_THEOREM",SOURCE_RAW_NAMES_THEOREM;
 "SOURCE_RAW_NAMES_OPAQUE",SOURCE_RAW_NAMES_OPAQUE;
 "SOURCE_FULL_NAMES_FLATTEN",SOURCE_FULL_NAMES_FLATTEN;
 "SOURCE_FULL_NAMES_SET_CONSTS",SOURCE_FULL_NAMES_SET_CONSTS;
 "SOURCE_FULL_NAMES_LIFT",SOURCE_FULL_NAMES_LIFT;
 "SOURCE_FULL_NAMES_INDUCTIVE",SOURCE_FULL_NAMES_INDUCTIVE;
 "SOURCE_FULL_NAMES_DECLARATION",SOURCE_FULL_NAMES_DECLARATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FULL NAME PRESERVATION VERIFIED] %s\n%!" name)source_full_name_preservation_theorems;;
