(* The ofReduce axiom is realized by the retained reduce identity and the
   installed Eq law. The identity is proved by actual opaque certification. *)
open Con_leche;;
open Graded_kernel;;
open Source_native;;
open Source_declaration_checks;;
open Source_semantic_services;;
open Source_value_scope;;
open Source_axiom_install;;
open Source_axiom_pins;;
open Source_axiom_readings;;
open Source_axiom_members;;
open Source_logic_values;;
open Source_trust_pins;;
open Source_reduce_certificate;;
let SOURCE_REDUCE_IDENTITY_RETAINED = new_definition
 `source_reduceIdentity S cval env c <=> !phi rho a.
   st_mem S a(interp S cval env (source_reduceElemTy c)phi rho) ==>
   st_app S (interp S cval env (EConst c [])phi rho)a=a`;;
let SOURCE_REDUCE_ELEMENT_UNIVERSE = prove
 (`!S cval env c phi rho. EnvModel_pred S env cval /\ source_reduceElemOk env c ==>
   st_mem S (interp S cval env (source_reduceElemTy c)phi rho)(st_typeU S (SUC 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_REDUCE_ELEM_OK; SOURCE_REDUCE_ELEM_TY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_IND_PIN_EXACT] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`natName`;`n_natRaw`;
     `phi:kname->num`;`rho:num->V`;`[]:klevel list`] EM_TYPE_OK);
    MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`source_boolName`;`CIIndAll source_boolCvA caps`;
     `phi:kname->num`;`rho:num->V`;`[]:klevel list`] EM_TYPE_OK)] THEN
  ASM_REWRITE_TAC[n_natRaw; SOURCE_BOOL_CV_A; toConstantVal; cv_lparams; cv_type; LENGTH; instL; LEVEL_SUBST; interp; LEVEL_EVAL] THEN MESON_TAC[]);;
let SOURCE_OF_REDUCE_NAMES_DISTINCT = prove
 (`~(source_ofReduceBoolName=source_ofReduceNatName)`,
  REWRITE_TAC[SOURCE_OF_REDUCE_BOOL_NAME; SOURCE_OF_REDUCE_NAT_NAME; injectivity "kname"; CONS_11; ARITH_EQ]);;
let SOURCE_OF_REDUCE_PIN_TYPE = prove
 (`!n. cv_type(source_ofReducePinA n)=cv_type(source_ofReduceRaw n)`,
  GEN_TAC THEN REWRITE_TAC[SOURCE_OF_REDUCE_PIN_A] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_OF_REDUCE_RAW; SOURCE_OF_REDUCE_OP; LET_DEF; LET_END_DEF; cv_type; SOURCE_OF_REDUCE_NAMES_DISTINCT]);;
let SOURCE_OF_REDUCE_MEMBER = prove
 (`!S cval env n phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI /\
   source_reduceElemOk env (source_ofReduceOp n) /\ source_reduceIdentity S cval env (source_ofReduceOp n) ==>
   st_mem S (st_pt S)(interp S cval env (cv_type(source_ofReduceRaw n))phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`source_ofReduceOp n`;`phi:kname->num`;`rho:num->V`]
    SOURCE_REDUCE_ELEMENT_UNIVERSE) THEN
  ASM_REWRITE_TAC[SOURCE_REDUCE_ELEMENT_NAME; SOURCE_AXIOM_HEAD_RHO] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_OF_REDUCE_RAW; LET_DEF; LET_END_DEF; cv_type; SOURCE_REDUCE_ELEMENT_NAME; q_ap3; q_ap2;
    el 0 (CONJUNCTS interp); el 4 (CONJUNCTS interp); el 6 (CONJUNCTS interp); SOURCE_AXIOM_HEAD_RHO;
    num_CONV `2`; ONE; vpush] THEN
  MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `b:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_app S (source_axiomHead S cval env phi (source_ofReduceOp n)[])a=a` ASSUME_TAC THENL
   [MP_TAC(SPECL [`phi:kname->num`;`rho:num->V`;`a:V`]
     (REWRITE_RULE[SOURCE_REDUCE_IDENTITY_RETAINED] (ASSUME `source_reduceIdentity S cval env (source_ofReduceOp n)`))) THEN
    ASM_REWRITE_TAC[SOURCE_REDUCE_ELEMENT_NAME; SOURCE_AXIOM_HEAD_RHO]; ALL_TAC] THEN
  SUBGOAL_THEN `st_app S (st_app S (st_app S (source_axiomHead S cval env phi eqName [LSucc LZero])
    (source_axiomHead S cval env phi (source_reduceElemName(source_ofReduceOp n))[]))a)b=st_eqv S a b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`eqCI`;`LSucc LZero`;`phi:kname->num`;
     `source_axiomHead S cval env phi (source_reduceElemName(source_ofReduceOp n))[]:V`;`a:V`;`b:V`] SOURCE_EQ_HEAD_LAW) THEN
    ASM_REWRITE_TAC[LEVEL_EVAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_POINT_PI THEN ASM_SIMP_TAC[SOURCE_LOGIC_EQV_ISTY] THEN
  ASM_MESON_TAC[ST_EQ_OF_MEM_EQV; ST_MEM_EQV_REFL]);;
let SOURCE_OF_REDUCE_ACCEPTED_MEMBER = prove
 (`!S cval env cv phi rho. SetTheory S /\ EnvModel_pred S env cval /\ source_ofReduceAxOk env cv /\
   source_reduceIdentity S cval env (source_ofReduceOp(cv_name cv)) ==>
   st_mem S (st_pt S)(interp S cval env (cv_type cv)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`env:kenv`;`cv:constant_val`] SOURCE_OF_REDUCE_AX_EXACT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_type cv=cv_type(source_ofReduceRaw(cv_name cv))` SUBST1_TAC THENL
   [MP_TAC(AP_TERM `cv_type` (ASSUME `cv=source_ofReducePinA(cv_name cv)`)) THEN REWRITE_TAC[SOURCE_OF_REDUCE_PIN_TYPE];
    MATCH_MP_TAC SOURCE_OF_REDUCE_MEMBER THEN ASM_REWRITE_TAC[]]);;
let SOURCE_OF_REDUCE_INSTALL = prove
 (`!S cval env r cv. SetTheory S /\ GradedEnvModel S env cval /\ source_envScoped env /\
   (!phi. source_callsSound S cval env phi r) /\ source_checkConstantVal r env cv=INR T /\ source_ofReduceAxOk env cv /\
   source_reduceIdentity S cval env (source_ofReduceOp(cv_name cv)) ==>
   GradedEnvModel S (MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))
    (extend_cval(cv_name cv)(\phi. st_pt S)cval) /\ source_envScoped(MK_env(CONS(CIAxiom cv)(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_AXIOM_WITNESS_INSTALL THEN EXISTS_TAC `r:source_calls` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_OF_REDUCE_ACCEPTED_MEMBER; GEM_LEGACY];
    ASM_MESON_TAC[SOURCE_SCOPE_AXIOM]]);;
let source_of_reduce_model_theorems = [
 "SOURCE_REDUCE_ELEMENT_UNIVERSE",SOURCE_REDUCE_ELEMENT_UNIVERSE;
 "SOURCE_OF_REDUCE_NAMES_DISTINCT",SOURCE_OF_REDUCE_NAMES_DISTINCT;
 "SOURCE_OF_REDUCE_PIN_TYPE",SOURCE_OF_REDUCE_PIN_TYPE;
 "SOURCE_OF_REDUCE_MEMBER",SOURCE_OF_REDUCE_MEMBER;
 "SOURCE_OF_REDUCE_ACCEPTED_MEMBER",SOURCE_OF_REDUCE_ACCEPTED_MEMBER;
 "SOURCE_OF_REDUCE_INSTALL",SOURCE_OF_REDUCE_INSTALL];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE OF REDUCE MODEL VERIFIED] %s\n%!" name) source_of_reduce_model_theorems;;
