(* Certified opaque installation establishes the identity used by ofReduce.
   The law is expressed in the extended environment's actual constant reading. *)
open Con_leche;;
open Source_native;;
open Source_declaration_checks;;
open Source_value_install;;
open Source_trust_pins;;
open Source_trust_stage;;
open Source_reduce_certificate;;
open Source_of_reduce_model;;
let SOURCE_CONSTANT_OTHER_EXTENSION = prove
 (`!S cval env ci w c us phi rho. ~(ci_name ci=c) ==>
   interp S (extend_cval(ci_name ci)w cval)(MK_env(CONS ci(env_consts env))(env_tables env))(EConst c us)phi rho=
   interp S cval env (EConst c us)phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[interp; ENV_FIND; env_consts; find_const; extend_cval] THEN ASM_MESON_TAC[]);;
let SOURCE_EMPTY_LEVEL_ARGUMENTS = prove
 (`!ks phi psi. Level_substFn phi ks []=Level_substFn psi ks []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[FUN_EQ_THM; LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; LEVEL_EVAL]);;
let SOURCE_CONSTANT_EMPTY_ARGUMENTS = prove
 (`!S cval env c phi psi rho sigma. interp S cval env (EConst c [])phi rho=interp S cval env (EConst c [])psi sigma`,
  REPEAT GEN_TAC THEN REWRITE_TAC[interp] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_ACCEPT_TAC SOURCE_EMPTY_LEVEL_ARGUMENTS);;
let SOURCE_REDUCE_ELEMENT_OTHER = prove
 (`!c. MEM c source_reduceOpNames ==> ~(c=source_reduceElemName c)`,
  REWRITE_TAC[SOURCE_REDUCE_OP_NAMES; MEM] THEN GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SOURCE_REDUCE_ELEM_NAME; SOURCE_REDUCE_NAT_NAME; SOURCE_REDUCE_BOOL_NAME; SOURCE_LEAN_NAME;
    natName; SOURCE_BOOL_NAME; injectivity "kname"; distinctness "kname"; CONS_11; ARITH_EQ]);;
let SOURCE_REDUCE_OP_PARAMETERS = prove
 (`!c. cv_lparams(source_reduceOpCvA c)=[]`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_OP_CV_A] THEN COND_CASES_TAC THEN REWRITE_TAC[SOURCE_REDUCE_OP_RAW; cv_lparams]);;
let SOURCE_REDUCE_OPAQUE_RETAINED = prove
 (`!S cval env r cv value out. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkOpaqueStage r env cv value=INR out /\
   MEM(cv_name cv)source_reduceOpNames ==>
   source_reduceIdentity S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval) out (cv_name cv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`out:kenv`] SOURCE_CHECK_OPAQUE_STAGE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`cv:constant_val`;`value:kexpr`;`out:kenv`] SOURCE_CHECK_OPAQUE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:source_calls`;`env:kenv`;`out:kenv`;`cv_name cv`;`value:kexpr`] SOURCE_CHECK_REDUCE_CERTIFICATES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams cv=[]` ASSUME_TAC THENL
   [SUBGOAL_THEN `cv=source_reduceOpCvA(cv_name cv)` MP_TAC THENL
     [MATCH_MP_TAC SOURCE_REDUCE_STORED_HEADER THEN EXISTS_TAC `env:kenv` THEN ASM_MESON_TAC[];
      DISCH_THEN(MP_TAC o AP_TERM `cv_lparams`) THEN REWRITE_TAC[SOURCE_REDUCE_OP_PARAMETERS]]; ALL_TAC] THEN
  SUBGOAL_THEN `~(cv_name cv=source_reduceElemName(cv_name cv))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_REDUCE_ELEMENT_OTHER]; ALL_TAC] THEN
  REWRITE_TAC[SOURCE_REDUCE_IDENTITY_RETAINED] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_REDUCE_ELEMENT_NAME] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIAxiom cv`;
    `source_valueReading S cval env value`;`source_reduceElemName(cv_name cv)`;`[]:klevel list`;`phi:kname->num`;`rho:num->V`]
    SOURCE_CONSTANT_OTHER_EXTENSION) THEN
  ASM_REWRITE_TAC[ci_name; toConstantVal] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find out (cv_name cv)=SOME(CIAxiom cv)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ENV_FIND; env_consts; find_const; ci_name; toConstantVal]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`extend_cval(cv_name cv)(source_valueReading S cval env value)cval`;
    `MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env)`;`phi:kname->num`;`rho:num->V`;
    `cv_name cv`;`[]:klevel list`;`CIAxiom cv`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[ENV_FIND; env_consts; find_const; ci_name; toConstantVal; extend_cval] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`r:source_calls`;`cv:constant_val`;`value:kexpr`;`out:kenv`]
    SOURCE_REDUCE_INSTALLED_IDENTITY) THEN ASM_REWRITE_TAC[extend_cval] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `rho:num->V` THEN
  REWRITE_TAC[SOURCE_REDUCE_ELEMENT_NAME] THEN ASM_MESON_TAC[SOURCE_CONSTANT_EMPTY_ARGUMENTS]);;
let source_reduce_retained_theorems = [
 "SOURCE_CONSTANT_OTHER_EXTENSION",SOURCE_CONSTANT_OTHER_EXTENSION;
 "SOURCE_EMPTY_LEVEL_ARGUMENTS",SOURCE_EMPTY_LEVEL_ARGUMENTS;
 "SOURCE_CONSTANT_EMPTY_ARGUMENTS",SOURCE_CONSTANT_EMPTY_ARGUMENTS;
 "SOURCE_REDUCE_ELEMENT_OTHER",SOURCE_REDUCE_ELEMENT_OTHER;
 "SOURCE_REDUCE_OP_PARAMETERS",SOURCE_REDUCE_OP_PARAMETERS;
 "SOURCE_REDUCE_OPAQUE_RETAINED",SOURCE_REDUCE_OPAQUE_RETAINED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE REDUCE RETAINED VERIFIED] %s\n%!" name) source_reduce_retained_theorems;;
