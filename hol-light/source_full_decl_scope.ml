(* Declaration syntax scopes persist through the complete actual dispatcher
   and arbitrary successful folds, without assuming checker soundness. *)
open Con_leche;;
open Source_block_scope_install;;
open Source_full_dispatch;;
let SOURCE_AXIOM_AFTER_DECL_SCOPE = prove
 (`!r env cv out. source_envScoped env /\ source_checkConstantVal r env cv=INR T /\
   source_checkAxiomAfter env cv=INR out ==> source_envScoped out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_AXIOM_AFTER_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_SCOPE_CONS THEN ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED;toConstantVal;const_value;distinctness "option"] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE]);;
let SOURCE_AXIOM_DECL_SCOPE = prove
 (`!r env cv out. source_envScoped env /\ source_checkAxiomStage r env cv=INR out ==> source_envScoped out`,
  REWRITE_TAC[SOURCE_CHECK_AXIOM_STAGE_RUN;SOURCE_CHECK_QUOTIENT_SOUND_RUN] THEN MESON_TAC[SOURCE_AXIOM_AFTER_DECL_SCOPE]);;
let SOURCE_NATIVE_DECL_SCOPE = prove
 (`!r pins env cv value hint out. source_envScoped env /\ source_checkDefnNative r pins env cv value hint=INR out ==>
   source_envScoped out`,
  REWRITE_TAC[SOURCE_DEFN_NATIVE_RUN;SOURCE_DEFN_STRUCTURAL_RUN] THEN MESON_TAC[SOURCE_SCOPE_DEFN]);;
let SOURCE_OPAQUE_DECL_SCOPE = prove
 (`!r env cv value out. source_envScoped env /\ source_checkOpaqueStage r env cv value=INR out ==> source_envScoped out`,
  REWRITE_TAC[SOURCE_CHECK_OPAQUE_STAGE_RUN] THEN MESON_TAC[SOURCE_SCOPE_OPAQUE]);;
let SOURCE_QUOTIENT_DECL_SCOPE = prove
 (`!env kind cv out. source_envScoped env /\ source_checkQuotient env kind cv=INR out ==> source_envScoped out`,
  REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN] THEN MESON_TAC[SOURCE_BASIS_SCOPE]);;
let SOURCE_FULL_INDUCTIVE_DECL_SCOPE = prove
 (`!r fe block np out. source_envScoped(source_flattenEnv fe) /\ source_checkFullInductive r fe block np=INR out ==>
   source_envScoped(source_flattenEnv out)`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN;SOURCE_FULL_LIFT_SUCCESS] THEN
  MESON_TAC[SOURCE_FULL_DECL_SET_CONSTS;SOURCE_BASIS_SCOPE;SOURCE_GENERAL_BLOCK_DECL_SCOPE]);;
let SOURCE_FULL_DECL_SYNTAX_SCOPE = prove
 (`!d r pins fe out. source_envScoped(source_flattenEnv fe) /\ source_checkFullDecl r pins fe d=INR out ==>
   source_envScoped(source_flattenEnv out)`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT_SUCCESS;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FULL_DECL_SET_CONSTS] THENL
  [ASM_MESON_TAC[SOURCE_AXIOM_DECL_SCOPE];ASM_MESON_TAC[SOURCE_NATIVE_DECL_SCOPE];
   ASM_MESON_TAC[SOURCE_SCOPE_THEOREM;SOURCE_CHECK_CONSTANT_UNIT];ASM_MESON_TAC[SOURCE_OPAQUE_DECL_SCOPE];
   ASM_MESON_TAC[SOURCE_BASIS_SCOPE];ASM_MESON_TAC[SOURCE_FULL_INDUCTIVE_DECL_SCOPE];ASM_MESON_TAC[SOURCE_QUOTIENT_DECL_SCOPE]]);;
let SOURCE_FULL_FOLD_DECL_SCOPE = prove
 (`!ds r pins fe out. source_envScoped(source_flattenEnv fe) /\ source_checkFullFold r pins fe ds=INR out ==>
   source_envScoped(source_flattenEnv out)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CHECK_FULL_FOLD;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_FULL_DECL_SYNTAX_SCOPE]);;
let SOURCE_FULL_EMPTY_DECL_SCOPE = prove
 (`source_envScoped(source_flattenEnv source_fullEmpty)`,
  REWRITE_TAC[SOURCE_ENV_SCOPED;ENV_FIND;SOURCE_FLATTEN_ENV;SOURCE_FULL_EMPTY;SOURCE_FULL_CONSTS;
   env_consts;find_const;distinctness "option"]);;
let SOURCE_ACCEPTED_FOLD_DECL_SCOPE = prove
 (`!ds r pins out. source_checkFullFold r pins source_fullEmpty ds=INR out ==> source_envScoped(source_flattenEnv out)`,
  MESON_TAC[SOURCE_FULL_FOLD_DECL_SCOPE;SOURCE_FULL_EMPTY_DECL_SCOPE]);;
let source_full_decl_scope_theorems=[
 "SOURCE_AXIOM_AFTER_DECL_SCOPE",SOURCE_AXIOM_AFTER_DECL_SCOPE;
 "SOURCE_AXIOM_DECL_SCOPE",SOURCE_AXIOM_DECL_SCOPE;
 "SOURCE_NATIVE_DECL_SCOPE",SOURCE_NATIVE_DECL_SCOPE;
 "SOURCE_OPAQUE_DECL_SCOPE",SOURCE_OPAQUE_DECL_SCOPE;
 "SOURCE_QUOTIENT_DECL_SCOPE",SOURCE_QUOTIENT_DECL_SCOPE;
 "SOURCE_FULL_INDUCTIVE_DECL_SCOPE",SOURCE_FULL_INDUCTIVE_DECL_SCOPE;
 "SOURCE_FULL_DECL_SYNTAX_SCOPE",SOURCE_FULL_DECL_SYNTAX_SCOPE;
 "SOURCE_FULL_FOLD_DECL_SCOPE",SOURCE_FULL_FOLD_DECL_SCOPE;
 "SOURCE_FULL_EMPTY_DECL_SCOPE",SOURCE_FULL_EMPTY_DECL_SCOPE;
 "SOURCE_ACCEPTED_FOLD_DECL_SCOPE",SOURCE_ACCEPTED_FOLD_DECL_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FULL DECL SCOPE VERIFIED] %s\n%!" name)source_full_decl_scope_theorems;;
