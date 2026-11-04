(* Lean.trustCompiler is realized by the stored True.intro value. *)
open Con_leche;;
open Graded_kernel;;
open Source_declaration_checks;;
open Source_semantic_services;;
open Source_value_scope;;
open Source_trust_pins;;
open Source_axiom_install;;
let SOURCE_TRUST_COMPILER_MEMBER = prove
 (`!S cval env cv phi rho. GradedEnvModel S env cval /\ source_trustCompilerOk env cv ==>
   st_mem S (cval source_trueIntroName phi)(interp S cval env (cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TRUST_COMPILER_EXACT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `CICtor source_trueIntroCvA 0 0`;`phi:kname->num`;`rho:num->V`] EM_MEM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GEM_LEGACY; SOURCE_ENV_FIND_MEMBER];
    ASM_REWRITE_TAC[SOURCE_TRUST_COMPILER_A; SOURCE_TRUE_INTRO_CV_A; toConstantVal; cv_type; ci_name; cv_name] THEN MESON_TAC[]]);;
let SOURCE_TRUST_COMPILER_INSTALL = prove
 (`!S cval env r cv. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\ source_trustCompilerOk env cv ==>
   GradedEnvModel S (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(cval source_trueIntroName)cval) /\
   source_envScoped(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_AXIOM_WITNESS_INSTALL THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_TRUST_COMPILER_MEMBER];
    ASM_MESON_TAC[SOURCE_SCOPE_AXIOM]]);;
let source_trust_compiler_model_theorems = [
 "SOURCE_TRUST_COMPILER_MEMBER",SOURCE_TRUST_COMPILER_MEMBER;
 "SOURCE_TRUST_COMPILER_INSTALL",SOURCE_TRUST_COMPILER_INSTALL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE TRUST COMPILER MODEL VERIFIED] %s\n%!" name) source_trust_compiler_model_theorems;;
