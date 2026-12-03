(* Complete actual declaration folds preserve the K capability shape.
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
open Source_k_capability_state;;
open Source_k_capability_install;;
open Source_full_dispatch;;
let SOURCE_K_SHAPE_DEFN = prove
 (`!r env cv value hint out. source_kShapeState env /\ source_checkDefnVal r env cv value hint=INR out ==>
   source_kShapeState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_DEFN_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let SOURCE_K_SHAPE_OPAQUE = prove
 (`!r env cv value out. source_kShapeState env /\ source_checkOpaqueVal r env cv value=INR out ==>
   source_kShapeState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let SOURCE_K_SHAPE_THEOREM = prove
 (`!r env cv value out. source_kShapeState env /\ source_checkThmVal r env cv value=INR out ==>
   source_kShapeState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let SOURCE_K_AXIOM_AFTER_CAPABILITY = prove
 (`!r env cv out. source_kShapeState env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_kShapeState out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_K_SHAPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_K_OTHER]);;
let SOURCE_K_AXIOM_CAPABILITY = prove
 (`!r env cv out. source_kShapeState env /\ source_checkAxiomStage r env cv=INR out ==> source_kShapeState out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_K_AXIOM_AFTER_CAPABILITY]);;
let SOURCE_K_NATIVE_CAPABILITY = prove
 (`!r pins env cv value hint out. source_kShapeState env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_kShapeState out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_K_SHAPE_DEFN]);;
let SOURCE_K_OPAQUE_CAPABILITY = prove
 (`!r env cv value out. source_kShapeState env /\ source_checkOpaqueStage r env cv value=INR out ==> source_kShapeState out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_K_SHAPE_OPAQUE]);;
let SOURCE_K_QUOTIENT_CAPABILITY = prove
 (`!env kind cv out. source_kShapeState env /\ source_checkQuotient env kind cv=INR out ==> source_kShapeState out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_K_SHAPE_BASIS]);;
let SOURCE_K_FULL_INDUCTIVE_CAPABILITY = prove
 (`!r fe block np out. source_kShapeState(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_kShapeState(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_K_SHAPE_FULL_SET_CONSTS;SOURCE_K_SHAPE_BASIS;SOURCE_K_SHAPE_GENERAL_BLOCK]);;
let SOURCE_K_FULL_DECL_CAPABILITY = prove
 (`!d r pins fe out. source_kShapeState(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_kShapeState(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_K_SHAPE_FULL_SET_CONSTS] THENL
  [ASM_MESON_TAC[SOURCE_K_AXIOM_CAPABILITY];ASM_MESON_TAC[SOURCE_K_NATIVE_CAPABILITY];
   ASM_MESON_TAC[SOURCE_K_SHAPE_THEOREM;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_K_OPAQUE_CAPABILITY];
   ASM_MESON_TAC[SOURCE_K_SHAPE_BASIS];ASM_MESON_TAC[SOURCE_K_FULL_INDUCTIVE_CAPABILITY];ASM_MESON_TAC[SOURCE_K_QUOTIENT_CAPABILITY]]);;
let SOURCE_K_FULL_FOLD_CAPABILITY = prove
 (`!ds r pins fe out. source_kShapeState(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_kShapeState(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_K_FULL_DECL_CAPABILITY]);;
let SOURCE_K_FULL_EMPTY_CAPABILITY = prove
 (`source_kShapeState(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_K_SHAPE_STATE;ENV_FIND;SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;
   env_consts;find_const;distinctness "option"]);;
let SOURCE_K_ACCEPTED_FOLD_CAPABILITY = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==> source_kShapeState(source_flattenEnv out)`,
  MESON_TAC[SOURCE_K_FULL_FOLD_CAPABILITY;SOURCE_K_FULL_EMPTY_CAPABILITY]);;
let SOURCE_ACCEPTED_K_CAPABILITY = prove
 (`!ds r pins out name cv caps. source_checkFullFold r pins source_fullEmpty ds=INR out /\
   Env_find(source_flattenEnv out)name=SOME(CIIndAll cv caps) /\ caps_ruleK caps ==>
   LENGTH(caps_ctors caps)=1`,
  MESON_TAC[SOURCE_K_ACCEPTED_FOLD_CAPABILITY;SOURCE_K_SHAPE_LOOKUP]);;
let source_k_capability_fold_theorems=[
 "SOURCE_K_SHAPE_DEFN",SOURCE_K_SHAPE_DEFN;
 "SOURCE_K_SHAPE_OPAQUE",SOURCE_K_SHAPE_OPAQUE;
 "SOURCE_K_SHAPE_THEOREM",SOURCE_K_SHAPE_THEOREM;
 "SOURCE_K_AXIOM_AFTER_CAPABILITY",SOURCE_K_AXIOM_AFTER_CAPABILITY;
 "SOURCE_K_AXIOM_CAPABILITY",SOURCE_K_AXIOM_CAPABILITY;
 "SOURCE_K_NATIVE_CAPABILITY",SOURCE_K_NATIVE_CAPABILITY;
 "SOURCE_K_OPAQUE_CAPABILITY",SOURCE_K_OPAQUE_CAPABILITY;
 "SOURCE_K_QUOTIENT_CAPABILITY",SOURCE_K_QUOTIENT_CAPABILITY;
 "SOURCE_K_FULL_INDUCTIVE_CAPABILITY",SOURCE_K_FULL_INDUCTIVE_CAPABILITY;
 "SOURCE_K_FULL_DECL_CAPABILITY",SOURCE_K_FULL_DECL_CAPABILITY;
 "SOURCE_K_FULL_FOLD_CAPABILITY",SOURCE_K_FULL_FOLD_CAPABILITY;
 "SOURCE_K_FULL_EMPTY_CAPABILITY",SOURCE_K_FULL_EMPTY_CAPABILITY;
 "SOURCE_K_ACCEPTED_FOLD_CAPABILITY",SOURCE_K_ACCEPTED_FOLD_CAPABILITY;
 "SOURCE_ACCEPTED_K_CAPABILITY",SOURCE_ACCEPTED_K_CAPABILITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE K CAPABILITY FOLD VERIFIED] %s\n%!" name)source_k_capability_fold_theorems;;
