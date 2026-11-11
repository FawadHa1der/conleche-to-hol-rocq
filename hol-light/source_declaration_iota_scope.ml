(* Every actual declaration branch preserves raw recursor scope, including
   arbitrary general blocks and the quotient/type and axiom special cases. *)
open Con_leche;;
open Source_basis_iota_scope;;
open Source_block_iota_install;;
open Source_full_dispatch;;
let SOURCE_DEFN_NATIVE_IOTA_SCOPE = prove
 (`!r pins env cv value hint out. source_iotaScoped env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_iotaScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN;SOURCE_CHECK_DEFN_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_OPAQUE_IOTA_SCOPE = prove
 (`!r env cv value out. source_iotaScoped env /\ source_checkOpaqueStage r env cv value=INR out ==> source_iotaScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN;SOURCE_CHECK_OPAQUE_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_THEOREM_IOTA_SCOPE = prove
 (`!r env cv value out. source_iotaScoped env /\ source_checkThmVal r env cv value=INR out ==> source_iotaScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_AXIOM_AFTER_IOTA_SCOPE = prove
 (`!env cv out. source_iotaScoped env /\ source_checkAxiomAfter env cv=INR out ==> source_iotaScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_IOTA_SCOPE_NONREC THEN ASM_REWRITE_TAC[distinctness "constant_info"]);;
let SOURCE_AXIOM_STAGE_IOTA_SCOPE = prove
 (`!r env cv out. source_iotaScoped env /\ source_checkAxiomStage r env cv=INR out ==> source_iotaScoped out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_AXIOM_AFTER_IOTA_SCOPE]);;
let SOURCE_QUOTIENT_IOTA_SCOPE = prove
 (`!env kind cv out. source_iotaScoped env /\ source_checkQuotient env kind cv=INR out ==> source_iotaScoped out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_IOTA_SCOPE]);;
let SOURCE_FULL_INDUCTIVE_IOTA_SCOPE = prove
 (`!r fe block np out. source_iotaScoped(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_iotaScoped(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_IOTA_SET_CONSTS;SOURCE_BASIS_IOTA_SCOPE;SOURCE_GENERAL_BLOCK_IOTA_SCOPE]);;
let SOURCE_FULL_DECL_IOTA_SCOPE = prove
 (`!d r pins fe out. source_iotaScoped(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_iotaScoped(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_IOTA_SET_CONSTS;SOURCE_AXIOM_STAGE_IOTA_SCOPE;SOURCE_DEFN_NATIVE_IOTA_SCOPE;
   SOURCE_THEOREM_IOTA_SCOPE;SOURCE_OPAQUE_IOTA_SCOPE;SOURCE_BASIS_IOTA_SCOPE;
   SOURCE_FULL_INDUCTIVE_IOTA_SCOPE;SOURCE_QUOTIENT_IOTA_SCOPE]);;
let SOURCE_FULL_FOLD_IOTA_SCOPE = prove
 (`!ds r pins fe out. source_iotaScoped(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_iotaScoped(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_FULL_DECL_IOTA_SCOPE]);;
let SOURCE_FULL_EMPTY_IOTA_SCOPE = prove
 (`source_iotaScoped(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_IOTA_SCOPED;SOURCE_RULES_SCOPED;SOURCE_RULE_RHS_SCOPED;ENV_FIND;
   SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;env_consts;find_const;distinctness "option"]);;
let SOURCE_ACCEPTED_FOLD_IOTA_SCOPE = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==>
   source_rulesScoped(source_flattenEnv out) /\ source_ruleRhsScoped(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_IOTA_SCOPE;SOURCE_FULL_EMPTY_IOTA_SCOPE;SOURCE_IOTA_SCOPED]);;
let source_declaration_iota_scope_theorems=[
 "SOURCE_DEFN_NATIVE_IOTA_SCOPE",SOURCE_DEFN_NATIVE_IOTA_SCOPE;
 "SOURCE_OPAQUE_IOTA_SCOPE",SOURCE_OPAQUE_IOTA_SCOPE;
 "SOURCE_THEOREM_IOTA_SCOPE",SOURCE_THEOREM_IOTA_SCOPE;
 "SOURCE_AXIOM_AFTER_IOTA_SCOPE",SOURCE_AXIOM_AFTER_IOTA_SCOPE;
 "SOURCE_AXIOM_STAGE_IOTA_SCOPE",SOURCE_AXIOM_STAGE_IOTA_SCOPE;
 "SOURCE_QUOTIENT_IOTA_SCOPE",SOURCE_QUOTIENT_IOTA_SCOPE;
 "SOURCE_FULL_INDUCTIVE_IOTA_SCOPE",SOURCE_FULL_INDUCTIVE_IOTA_SCOPE;
 "SOURCE_FULL_DECL_IOTA_SCOPE",SOURCE_FULL_DECL_IOTA_SCOPE;
 "SOURCE_FULL_FOLD_IOTA_SCOPE",SOURCE_FULL_FOLD_IOTA_SCOPE;
 "SOURCE_FULL_EMPTY_IOTA_SCOPE",SOURCE_FULL_EMPTY_IOTA_SCOPE;
 "SOURCE_ACCEPTED_FOLD_IOTA_SCOPE",SOURCE_ACCEPTED_FOLD_IOTA_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE DECLARATION IOTA SCOPE VERIFIED] %s\n%!" name)source_declaration_iota_scope_theorems;;
