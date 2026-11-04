(* Installation of a checked axiom from a constructed semantic witness. The
   theorem has no arbitrary truth premise about the named standard axioms. *)
open Con_leche;;
open Graded_kernel;;
open Source_major;;
open Source_constants;;
open Source_semantic_services;;
open Source_declaration_checks;;
open Source_declaration_semantics;;
open Source_value_install;;
open Source_value_scope;;
let SOURCE_FIND_CONST_MEMBER = prove
 (`!cs n ci. find_const cs n=SOME ci ==> MEM ci cs`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[find_const; MEM; distinctness "option"] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_ENV_FIND_MEMBER = prove
 (`!env n ci. Env_find env n=SOME ci ==> MEM ci(env_consts env)`,
  REWRITE_TAC[ENV_FIND; SOURCE_FIND_CONST_MEMBER]);;
let SOURCE_AXIOM_WITNESS_INSTALL = prove
 (`!S cval env r cv w. SetTheory S /\ GradedEnvModel S env cval /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\
   (!phi rho. st_mem S (w phi)(interp S cval env (cv_type cv)phi rho)) ==>
   GradedEnvModel S (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)) (extend_cval(cv_name cv)w cval)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`CIAxiom cv`;`w:(kname->num)->V`] SOURCE_GRADED_MODEL_EXTEND) THEN
  REWRITE_TAC[ci_name; toConstantVal; const_value; distinctness "option"] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`] SOURCE_CHECK_CONSTANT_RUN) THEN
  ASM_REWRITE_TAC[SOURCE_RESERVED_BASIS_NAMES; MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(cv_name cv=falseName) /\ ~(cv_name cv=emptyName) /\ ~(cv_name cv=eqName)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
    `r:source_calls`;`cv:constant_val`;`rho:num->V`] SOURCE_DECLARATION_TYPE) THEN ASM_REWRITE_TAC[SOURCE_GRADEDTY]);;
let SOURCE_SCOPE_AXIOM = prove
 (`!env r cv. source_envScoped env /\ source_checkConstantVal r env cv=INR T ==>
   source_envScoped(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_SCOPE_CONS THEN
  ASM_REWRITE_TAC[SOURCE_CONSTANT_SCOPED; toConstantVal; const_value; distinctness "option"] THEN
  ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_SCOPE]);;
let source_axiom_install_theorems = [
 "SOURCE_FIND_CONST_MEMBER",SOURCE_FIND_CONST_MEMBER;
 "SOURCE_ENV_FIND_MEMBER",SOURCE_ENV_FIND_MEMBER;
 "SOURCE_AXIOM_WITNESS_INSTALL",SOURCE_AXIOM_WITNESS_INSTALL;
 "SOURCE_SCOPE_AXIOM",SOURCE_SCOPE_AXIOM];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE AXIOM INSTALL VERIFIED] %s\n%!" name) source_axiom_install_theorems;;
