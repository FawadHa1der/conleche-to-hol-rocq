(* Source-style semantic checker judgments. These lemmas retain the typed
   application slots needed by unconditional beta/iota and congruence. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
let GradedEnvModel = new_definition
 `GradedEnvModel S env cval <=> EnvModel_pred S env cval /\
    (!c ci. Env_find env c = SOME ci ==> !phi rho. GradedDenoted S cval env (cv_type (toConstantVal ci)) phi rho) /\
    (!c ci v. Env_find env c = SOME ci /\ const_value ci = SOME v ==> !phi rho. GradedDenoted S cval env v phi rho)`;;
let () = Printf.printf "[GRADED KERNEL] GEM_LEGACY\n%!";;
let GEM_LEGACY = prove
 (`!S env cval. GradedEnvModel S env cval ==> EnvModel_pred S env cval`,
  SIMP_TAC[GradedEnvModel]);;
let () = Printf.printf "[GRADED KERNEL] GEM_TYPE\n%!";;
let GEM_TYPE = prove
 (`!S env cval c ci phi rho ls. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\
    LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) ==>
    GradedDenoted S cval env (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho /\
    st_IsTy S (interp S cval env (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho) /\
    st_mem S (interp S cval env (EConst c ls) phi rho)
      (interp S cval env (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci))) phi rho)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedEnvModel; GRADED_INSTL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `c:kname`; `ci:constant_info`;
      `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_TYPE_OK) THEN ASM_SIMP_TAC[]]);;
let () = Printf.printf "[GRADED KERNEL] GEM_UNFOLD\n%!";;
let GEM_UNFOLD = prove
 (`!S env cval c ci v phi rho ls. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\ const_value ci = SOME v /\
    LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) ==>
    GradedDenoted S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho /\
    cval c (Level_substFn phi (cv_lparams (toConstantVal ci)) ls) = interp S cval env (instL (cv_lparams (toConstantVal ci)) ls v) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedEnvModel; GRADED_INSTL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `c:kname`; `ci:constant_info`; `v:kexpr`;
      `phi:kname->num`; `rho:num->V`; `ls:klevel list`] EM_UNFOLD) THEN ASM_SIMP_TAC[]]);;
let () = Printf.printf "[GRADED KERNEL] ST_ISTY_NE_PT\n%!";;
let ST_ISTY_NE_PT = prove
 (`!S A. st_IsTy S A ==> ~(A = st_pt S)`, SIMP_TAC[st_IsTy]);;
let () = Printf.printf "[GRADED KERNEL] ST_ISTY_EQ_OF_NONPT\n%!";;
let ST_ISTY_EQ_OF_NONPT = prove
 (`!S A a b. st_IsTy S A /\ st_mem S a A /\ st_mem S b A /\
    (~(a = st_pt S) /\ ~(b = st_pt S) ==> a = b) ==> a = b`,
  REWRITE_TAC[st_IsTy; st_Strict1] THEN MESON_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GFN_NE_PT\n%!";;
let GFN_NE_PT = prove
 (`!S cval env phi rho f a. ~(interp S cval env (EApp f a) phi rho = st_pt S) ==>
    ~(interp S cval env f phi rho = st_pt S)`,
  REWRITE_TAC[interp] THEN MESON_TAC[SPINE_APP_PT]);;
let () = Printf.printf "[GRADED KERNEL] GRED_REFL_SOUND\n%!";;
let GRED_REFL_SOUND = prove
 (`!S cval env Gamma e. GRedSem S cval env Gamma e e`, REWRITE_TAC[GRedSem] THEN SIMP_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GRED_TRANS_SOUND\n%!";;
let GRED_TRANS_SOUND = prove
 (`!S cval env Gamma e1 e2 e3. GRedSem S cval env Gamma e1 e2 /\ GRedSem S cval env Gamma e2 e3 ==>
    GRedSem S cval env Gamma e1 e3`, REWRITE_TAC[GRedSem] THEN MESON_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GRED_APPFN_SOUND\n%!";;
let GRED_APPFN_SOUND = prove
 (`!S cval env Gamma f f' a. GRedSem S cval env Gamma f f' ==>
    GRedSem S cval env Gamma (EApp f a) (EApp f' a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(interp S cval env f phi rho = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC GFN_NE_PT THEN EXISTS_TAC `a:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp f a) phi rho` THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`phi:kname->num`; `rho:num->V`] (REWRITE_RULE[GRedSem] (ASSUME `GRedSem S cval env Gamma f f'`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GradedDenoted] THEN ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`p:bool`; `A:V`; `B:V->V`] THEN ASM_MESON_TAC[];
    REWRITE_TAC[interp] THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[GRADED KERNEL] GRED_ZETA_SOUND\n%!";;
let GRED_ZETA_SOUND = prove
 (`!S cval env Gamma ty v b. GRedSem S cval env Gamma (ELet ty v b) (inst0 b v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GRedSem; GradedDenoted; interp; INTERP_INST0] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GRADED_INST0]);;
let () = Printf.printf "[GRADED KERNEL] GRED_DELTA_SOUND\n%!";;
let GRED_DELTA_SOUND = prove
 (`!S cval env Gamma c ls ci v. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\ const_value ci = SOME v /\
    LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) ==>
    GRedSem S cval env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `c:kname`; `ls:klevel list`; `ci:constant_info`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC GEM_UNFOLD THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GRED_BETA_SOUND\n%!";;
let GRED_BETA_SOUND = prove
 (`!S cval env Gamma A b a. SetTheory S ==> GRedSem S cval env Gamma (EApp (ELam A b) a) (inst0 b a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(interp S cval env (ELam A b) phi rho = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC GFN_NE_PT THEN EXISTS_TAC `a:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp (ELam A b) a) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lam") (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `A0:V` (X_CHOOSE_THEN `B0:V->V` STRIP_ASSUME_TAC))))) THEN
  USE_THEN "lam" (MP_TAC o REWRITE_RULE[GradedDenoted]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (ELam A b) phi rho) (st_piV S (interp S cval env A phi rho) B)` ASSUME_TAC THENL
   [REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env a phi rho) (interp S cval env A phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC [`interp S cval env (ELam A b) phi rho`; `B:V->V`] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`p:bool`; `A0:V`; `B0:V->V`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GRADED_INST0];
    REWRITE_TAC[interp; INTERP_INST0] THEN MATCH_MP_TAC ST_APP_LAMV_ALL THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[GRADED KERNEL] GINFER_BVAR_SOUND\n%!";;
let GINFER_BVAR_SOUND = prove
 (`!S cval env Gamma i A. ctx_lookup Gamma i = SOME A ==> GInferSem S cval env Gamma (EBVar i) (liftN (SUC i) 0 A)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GInferSem; GradedDenoted; GRADED_LIFTN; interp; INTERP_LIFTN] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GSAT_LOOKUP THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GINFER_SORT_SOUND\n%!";;
let GINFER_SORT_SOUND = prove
 (`!S cval env Gamma u. SetTheory S ==> GInferSem S cval env Gamma (ESort u) (ESort (LSucc u))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GInferSem; GradedDenoted; interp; LEVEL_EVAL] THEN ASM_SIMP_TAC[ST_ISTY_TYPEU; ST_TYPEU_MEM_TYPEU_SUCC]);;
let () = Printf.printf "[GRADED KERNEL] GINFER_CONST_SOUND\n%!";;
let GINFER_CONST_SOUND = prove
 (`!S cval env Gamma c ls ci. GradedEnvModel S env cval /\ Env_find env c = SOME ci /\
    LENGTH ls = LENGTH (cv_lparams (toConstantVal ci)) ==>
    GInferSem S cval env Gamma (EConst c ls) (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GInferSem; GradedDenoted] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL [EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC GEM_TYPE THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[GRADED KERNEL] GMEM_TYPEU_OF\n%!";;
let GMEM_TYPEU_OF = prove
 (`!S cval env Gamma A s u phi rho. GInferSem S cval env Gamma A s /\ GRedSem S cval env Gamma s (ESort u) /\
    GSat S cval env Gamma phi rho ==> GradedDenoted S cval env A phi rho /\ st_mem S (interp S cval env A phi rho) (st_typeU S (Level_eval phi u))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GInferSem; GRedSem; interp] THEN MESON_TAC[ST_ISTY_NE_PT]);;
let g_use th rews = ASSUM_LIST(fun hs -> STRIP_ASSUME_TAC(SIMP_RULE (hs @ rews) th));;
let () = Printf.printf "[GRADED KERNEL] GINFER_AT\n%!";;
let GINFER_AT = prove
 (`!S cval env Gamma e ty phi rho. GInferSem S cval env Gamma e ty /\ GSat S cval env Gamma phi rho ==>
    GradedDenoted S cval env e phi rho /\ GradedDenoted S cval env ty phi rho /\
    st_IsTy S (interp S cval env ty phi rho) /\ st_mem S (interp S cval env e phi rho) (interp S cval env ty phi rho)`,
  SIMP_TAC[GInferSem]);;
let () = Printf.printf "[GRADED KERNEL] GRED_AT\n%!";;
let GRED_AT = prove
 (`!S cval env Gamma e e' phi rho. GRedSem S cval env Gamma e e' /\ GSat S cval env Gamma phi rho /\
    GradedDenoted S cval env e phi rho /\ ~(interp S cval env e phi rho = st_pt S) ==>
    GradedDenoted S cval env e' phi rho /\ interp S cval env e phi rho = interp S cval env e' phi rho`,
  SIMP_TAC[GRedSem]);;
let () = Printf.printf "[GRADED KERNEL] GINFER_APP_SOUND\n%!";;
let GINFER_APP_SOUND = prove
 (`!S cval env Gamma f a tf A B ta. SetTheory S /\ GInferSem S cval env Gamma f tf /\
    GRedSem S cval env Gamma tf (EForall A B) /\ GInferSem S cval env Gamma a ta /\ GDefEqSem S cval env Gamma ta A ==>
    GInferSem S cval env Gamma (EApp f a) (inst0 B a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GInferSem] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `f:kexpr`; `tf:kexpr`;
    `phi:kname->num`; `rho:num->V`] GINFER_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `tf:kexpr`; `EForall A B`;
    `phi:kname->num`; `rho:num->V`] GRED_AT) [ST_ISTY_NE_PT] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `a:kexpr`; `ta:kexpr`;
    `phi:kname->num`; `rho:num->V`] GINFER_AT) [] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall A B) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env ta phi rho = interp S cval env A phi rho` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma ta A` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env f phi rho) (st_piV S (interp S cval env A phi rho) (\x. interp S cval env B phi (vpush x rho)))` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env f phi rho) (interp S cval env tf phi rho)` THEN ASM_REWRITE_TAC[interp]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_APP_TYPED THEN MAP_EVERY EXISTS_TAC [`interp S cval env A phi rho`; `\x:V. interp S cval env B phi (vpush x rho)`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GRADED_INST0; INTERP_INST0] THEN REWRITE_TAC[interp] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A phi rho`; `\x:V. interp S cval env B phi (vpush x rho)`;
    `interp S cval env f phi rho`; `interp S cval env a phi rho`] ST_APP_MEM_PIV_ALL)) THEN ASM_REWRITE_TAC[]);;
let GDEFEQ_REFL_SOUND = prove
 (`!S cval env Gamma e. GDefEqSem S cval env Gamma e e`, REWRITE_TAC[GDefEqSem] THEN SIMP_TAC[]);;
let GDEFEQ_SYMM_SOUND = prove
 (`!S cval env Gamma a b. GDefEqSem S cval env Gamma a b ==> GDefEqSem S cval env Gamma b a`,
  REWRITE_TAC[GDefEqSem] THEN MESON_TAC[]);;
let GDEFEQ_REDL_SOUND = prove
 (`!S cval env Gamma a a' b. GRedSem S cval env Gamma a a' /\ GDefEqSem S cval env Gamma a' b ==>
    GDefEqSem S cval env Gamma a b`, REWRITE_TAC[GRedSem; GDefEqSem] THEN MESON_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GAPP_SLOT\n%!";;
let GAPP_SLOT = prove
 (`!S cval env phi rho f a. SetTheory S /\ GradedDenoted S cval env (EApp f a) phi rho /\
    ~(interp S cval env (EApp f a) phi rho = st_pt S) ==>
    ?A B. st_mem S (interp S cval env f phi rho) (st_piSet S A B) /\ st_mem S (interp S cval env a phi rho) A /\ st_IsTy S A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN ASM_CASES_TAC `p:bool` THENL
   [UNDISCH_TAC `st_mem S (interp S cval env f phi rho) (st_piR S p A B)` THEN
    ASM_SIMP_TAC[st_piR; ST_ITEV_TRUE; ST_MEM_TRUTHVAL] THEN
    UNDISCH_TAC `~(interp S cval env (EApp f a) phi rho = st_pt S)` THEN
    REWRITE_TAC[interp] THEN MESON_TAC[SPINE_APP_PT];
    MAP_EVERY EXISTS_TAC [`A:V`; `B:V->V`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `st_mem S (interp S cval env f phi rho) (st_piR S p A B)` THEN ASM_SIMP_TAC[st_piR; ST_ITEV_FALSE]]);;
let () = Printf.printf "[GRADED KERNEL] GDEFEQ_APP_SOUND\n%!";;
let GDEFEQ_APP_SOUND = prove
 (`!S cval env Gamma f1 a1 f2 a2. SetTheory S /\ GDefEqSem S cval env Gamma f1 f2 /\ GDefEqSem S cval env Gamma a1 a2 ==>
    GDefEqSem S cval env Gamma (EApp f1 a1) (EApp f2 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`; `f1:kexpr`; `a1:kexpr`] GAPP_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A1:V` (X_CHOOSE_THEN `B1:V->V` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`; `f2:kexpr`; `a2:kexpr`] GAPP_SLOT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A2:V` (X_CHOOSE_THEN `B2:V->V` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `GradedDenoted S cval env f1 phi rho /\ GradedDenoted S cval env a1 phi rho /\
    GradedDenoted S cval env f2 phi rho /\ GradedDenoted S cval env a2 phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedDenoted]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env f1 phi rho = interp S cval env f2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma f1 f2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[GFN_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `A1:V = A2` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `B1:V->V`; `B2:V->V`; `interp S cval env f1 phi rho`] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env a1 phi rho = interp S cval env a2 phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `A1:V`] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      UNDISCH_TAC `GDefEqSem S cval env Gamma a1 a2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp]);;
let () = Printf.printf "[GRADED KERNEL] GINFER_LAM_SOUND\n%!";;
let GINFER_LAM_SOUND = prove
 (`!S cval env Gamma A b s bt u. SetTheory S /\ GInferSem S cval env Gamma A s /\
    GRedSem S cval env Gamma s (ESort u) /\ GInferSem S cval env (CONS A Gamma) b bt ==>
    GInferSem S cval env Gamma (ELam A b) (EForall A bt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GInferSem] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `A:kexpr`; `s:kexpr`; `u:klevel`;
    `phi:kname->num`; `rho:num->V`] GMEM_TYPEU_OF) [] THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `Level_eval phi u` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. st_mem S x (interp S cval env A phi rho) ==>
    GradedDenoted S cval env b phi (vpush x rho) /\ GradedDenoted S cval env bt phi (vpush x rho) /\
    st_IsTy S (interp S cval env bt phi (vpush x rho)) /\
    st_mem S (interp S cval env b phi (vpush x rho)) (interp S cval env bt phi (vpush x rho))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GINFER_AT THEN EXISTS_TAC `CONS (A:kexpr) Gamma` THEN ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `A:kexpr`; `b:kexpr`; `\x:V. interp S cval env bt phi (vpush x rho)`] GRADED_LAM_MEM)) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[interp]) THEN ASM_REWRITE_TAC[interp] THEN
  CONJ_TAC THENL [MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_SIMP_TAC[]; ASM_SIMP_TAC[ST_ISTY_PIV]]);;

let () = Printf.printf "[GRADED KERNEL] GINFER_PI_SOUND\n%!";;
let GINFER_PI_SOUND = prove
 (`!S cval env Gamma A B s t u v.
     SetTheory S /\
     GInferSem S cval env Gamma A s /\
     GRedSem S cval env Gamma s (ESort u) /\
     GInferSem S cval env (CONS A Gamma) B t /\
     GRedSem S cval env (CONS A Gamma) t (ESort v)
     ==> GInferSem S cval env Gamma (EForall A B) (ESort (LIMax u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GInferSem] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`;
                  `A:kexpr`; `s:kexpr`; `u:klevel`; `phi:kname->num`; `rho:num->V`]
            GMEM_TYPEU_OF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S (interp S cval env A phi rho)` ASSUME_TAC THENL
  [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU];
   SUBGOAL_THEN
     `!x. st_mem S x (interp S cval env A phi rho)
          ==> GradedDenoted S cval env B phi (vpush x rho) /\
              st_mem S (interp S cval env B phi (vpush x rho)) (st_typeU S (Level_eval phi v))`
     ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GMEM_TYPEU_OF THEN
    MAP_EVERY EXISTS_TAC [`CONS (A:kexpr) Gamma`; `t:kexpr`] THEN
    ASM_REWRITE_TAC[GSAT_CONS];
    SUBGOAL_THEN `!x. st_mem S x (interp S cval env A phi rho) ==> st_IsTy S (interp S cval env B phi (vpush x rho))` ASSUME_TAC THENL
     [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
    ASM_SIMP_TAC[GradedDenoted; interp; LEVEL_EVAL; ST_ISTY_TYPEU] THEN
    MATCH_MP_TAC ST_PIV_MEM_TYPEU THEN ASM_SIMP_TAC[]]]);;

let () = Printf.printf "[GRADED KERNEL] GINFER_LETE_SOUND\n%!";;
let GINFER_LETE_SOUND = prove
 (`!S cval env Gamma T v b s tv B u.
     GInferSem S cval env Gamma T s /\
     GRedSem S cval env Gamma s (ESort u) /\
     GInferSem S cval env Gamma v tv /\
     GDefEqSem S cval env Gamma tv T /\
     GInferSem S cval env Gamma (inst0 b v) B
     ==> GInferSem S cval env Gamma (ELet T v b) B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GInferSem] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env v phi rho` ASSUME_TAC THENL
  [UNDISCH_TAC `GInferSem S cval env Gamma v tv` THEN REWRITE_TAC[GInferSem] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN
     `GradedDenoted S cval env (inst0 b v) phi rho /\
      GradedDenoted S cval env B phi rho /\
      st_IsTy S (interp S cval env B phi rho) /\
      st_mem S (interp S cval env (inst0 b v) phi rho) (interp S cval env B phi rho)`
     STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `GInferSem S cval env Gamma (inst0 b v) B` THEN REWRITE_TAC[GInferSem] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `GradedDenoted S cval env (inst0 b v) phi rho` THEN
    UNDISCH_TAC `st_mem S (interp S cval env (inst0 b v) phi rho) (interp S cval env B phi rho)` THEN
    ASM_SIMP_TAC[GRADED_INST0; INTERP_INST0; GradedDenoted; interp]]]);;

let () = Printf.printf "[GRADED KERNEL] GINFER_LITNAT_SOUND\n%!";;
let GINFER_LITNAT_SOUND = prove
 (`!S cval env Gamma n ty.
     natLit_wf env /\
     GInferSem S cval env Gamma (natLitToConstructor n) ty
     ==> GInferSem S cval env Gamma (ELit (LitNat n)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GInferSem; GradedDenoted; WellDenoted_lit; interp; interp_lit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `GradedDenoted S cval env (natLitToConstructor n) phi rho /\
     GradedDenoted S cval env ty phi rho /\
     st_IsTy S (interp S cval env ty phi rho) /\
     st_mem S (interp S cval env (natLitToConstructor n) phi rho) (interp S cval env ty phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `GInferSem S cval env Gamma (natLitToConstructor n) ty` THEN
   REWRITE_TAC[GInferSem] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN `interp_natLit S cval phi n = interp S cval env (natLitToConstructor n) phi rho` SUBST1_TAC THENL
   [MP_TAC (ISPECL [`n:num`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_NATLIT_OF_WF) THEN
    MP_TAC (ISPECL [`natLitToConstructor n`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
    ASM_SIMP_TAC[GRADED_STRUCTURAL] THEN MESON_TAC[DENOTES_FUNCTIONAL];
    ASM_REWRITE_TAC[]]]);;

let () = Printf.printf "[GRADED KERNEL] GINFER_LITSTR_SOUND\n%!";;
let GINFER_LITSTR_SOUND = prove
 (`!S cval env Gamma s ty.
     strLit_wf env /\
     GInferSem S cval env Gamma (strLitToConstructor s) ty
     ==> GInferSem S cval env Gamma (ELit (LitStr s)) ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GInferSem; GradedDenoted; WellDenoted_lit; interp; interp_lit] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `GradedDenoted S cval env (strLitToConstructor s) phi rho /\
     GradedDenoted S cval env ty phi rho /\
     st_IsTy S (interp S cval env ty phi rho) /\
     st_mem S (interp S cval env (strLitToConstructor s) phi rho) (interp S cval env ty phi rho)`
    STRIP_ASSUME_TAC THENL
  [UNDISCH_TAC `GInferSem S cval env Gamma (strLitToConstructor s) ty` THEN
   REWRITE_TAC[GInferSem] THEN ASM_MESON_TAC[];
   SUBGOAL_THEN `interp_strLit S cval phi s = interp S cval env (strLitToConstructor s) phi rho` SUBST1_TAC THENL
   [MP_TAC (ISPECL [`s:num list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_STRLIT_OF_WF) THEN
    MP_TAC (ISPECL [`strLitToConstructor s`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                    `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
    ASM_SIMP_TAC[GRADED_STRUCTURAL] THEN MESON_TAC[DENOTES_FUNCTIONAL];
    ASM_REWRITE_TAC[]]]);;
let GDefEqInSem = new_definition
 `GDefEqInSem S cval env Gamma ty a b <=> !phi rho. GSat S cval env Gamma phi rho /\
    GradedDenoted S cval env ty phi rho /\ st_IsTy S (interp S cval env ty phi rho) /\
    GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env b phi rho /\
    st_mem S (interp S cval env a phi rho) (interp S cval env ty phi rho) /\
    st_mem S (interp S cval env b phi rho) (interp S cval env ty phi rho)
    ==> interp S cval env a phi rho = interp S cval env b phi rho`;;
let GDEFEQIN_OF_SOUND = prove
 (`!S cval env Gamma ty a b. GDefEqSem S cval env Gamma a b ==> GDefEqInSem S cval env Gamma ty a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GDefEqSem; GDefEqInSem] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env ty phi rho`] THEN ASM_MESON_TAC[]);;
let GDEFEQIN_SYMM_SOUND = prove
 (`!S cval env Gamma ty a b. GDefEqInSem S cval env Gamma ty a b ==> GDefEqInSem S cval env Gamma ty b a`,
  REWRITE_TAC[GDefEqInSem] THEN MESON_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GDEFEQ_PI_SOUND\n%!";;
let GDEFEQ_PI_SOUND = prove
 (`!S cval env Gamma A1 B1 A2 B2. GDefEqSem S cval env Gamma A1 A2 /\
    GDefEqSem S cval env (CONS A2 Gamma) B1 B2 ==> GDefEqSem S cval env Gamma (EForall A1 B1) (EForall A2 B2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall A1 B1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall A2 B2) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma A1 A2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  UNDISCH_TAC `GDefEqSem S cval env (CONS A2 Gamma) B1 B2` THEN REWRITE_TAC[GDefEqSem] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]);;
let () = Printf.printf "[GRADED KERNEL] GDEFEQ_LAM_SOUND\n%!";;
let GDEFEQ_LAM_SOUND = prove
 (`!S cval env Gamma A1 b1 A2 b2 t1 t2. GDefEqSem S cval env Gamma A1 A2 /\
    GDefEqSem S cval env (CONS A2 Gamma) b1 b2 /\ GInferSem S cval env (CONS A2 Gamma) b1 t1 /\
    GInferSem S cval env (CONS A2 Gamma) b2 t2 /\ GDefEqSem S cval env (CONS A2 Gamma) t1 t2 ==>
    GDefEqSem S cval env Gamma (ELam A1 b1) (ELam A2 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A2 b2) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma A1 A2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS A2 Gamma) phi (vpush x rho)` ASSUME_TAC THENL [ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `CONS (A2:kexpr) Gamma`; `b1:kexpr`; `t1:kexpr`;
    `phi:kname->num`; `vpush x (rho:num->V)`] GINFER_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `CONS (A2:kexpr) Gamma`; `b2:kexpr`; `t2:kexpr`;
    `phi:kname->num`; `vpush x (rho:num->V)`] GINFER_AT) [] THEN
  SUBGOAL_THEN `interp S cval env t1 phi (vpush x rho) = interp S cval env t2 phi (vpush x rho)` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env (CONS A2 Gamma) t1 t2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env t2 phi (vpush x rho)`] THEN
  REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    UNDISCH_TAC `GDefEqSem S cval env (CONS A2 Gamma) b1 b2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[]]);;
let GDEFEQ_SORT_SOUND = prove
 (`!S cval env Gamma u v. Level_isEquiv u v ==> GDefEqSem S cval env Gamma (ESort u) (ESort v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GDefEqSem; interp] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC LEVEL_ISEQUIV_SOUND THEN ASM_REWRITE_TAC[]);;
let GDEFEQ_CONST_SOUND = prove
 (`!S cval env Gamma c us vs. Level_isEquivList us vs ==> GDefEqSem S cval env Gamma (EConst c us) (EConst c vs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[GDefEqSem; interp] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC LEVEL_SUBSTFN_CONGR THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GDEFEQ_PROOFIRREL_SOUND\n%!";;
let GDEFEQ_PROOFIRREL_SOUND = prove
 (`!S cval env Gamma a ta tta b u. SetTheory S /\ GInferSem S cval env Gamma a ta /\
    GInferSem S cval env Gamma ta tta /\ GRedSem S cval env Gamma tta (ESort u) /\ Level_isEquiv u LZero ==>
    GDefEqSem S cval env Gamma a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Level_eval phi u = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:klevel`; `LZero`; `phi:kname->num`] LEVEL_ISEQUIV_SOUND) THEN ASM_REWRITE_TAC[LEVEL_EVAL]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `ta:kexpr`; `tta:kexpr`; `u:klevel`;
    `phi:kname->num`; `rho:num->V`] GMEM_TYPEU_OF) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `a:kexpr`; `ta:kexpr`;
    `phi:kname->num`; `rho:num->V`] GINFER_AT) [] THEN
  UNDISCH_TAC `st_mem S (interp S cval env ta phi rho) (st_typeU S 0)` THEN
  ASM_SIMP_TAC[st_typeU; ST_MEM_UNIV_ZERO] THEN ASM_MESON_TAC[]);;
let GAPP_DOMAIN = prove
 (`!S cval env phi rho f a A B. SetTheory S /\ GradedDenoted S cval env (EApp f a) phi rho /\
    ~(interp S cval env (EApp f a) phi rho = st_pt S) /\
    st_mem S (interp S cval env f phi rho) (st_piV S A B) ==> st_mem S (interp S cval env a phi rho) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(interp S cval env f phi rho = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC GFN_NE_PT THEN EXISTS_TAC `a:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp f a) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC [`interp S cval env f phi rho`; `B:V->V`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[GRADED KERNEL] GDEFEQ_APPIN_SOUND\n%!";;
let GDEFEQ_APPIN_SOUND = prove
 (`!S cval env Gamma f1 a1 f2 a2 tf S0 B. SetTheory S /\ GDefEqSem S cval env Gamma f1 f2 /\
    GInferSem S cval env Gamma f1 tf /\ GRedSem S cval env Gamma tf (EForall S0 B) /\ GDefEqInSem S cval env Gamma S0 a1 a2 ==>
    GDefEqSem S cval env Gamma (EApp f1 a1) (EApp f2 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env f1 phi rho /\ GradedDenoted S cval env a1 phi rho /\
    GradedDenoted S cval env f2 phi rho /\ GradedDenoted S cval env a2 phi rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedDenoted]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `f1:kexpr`; `tf:kexpr`;
    `phi:kname->num`; `rho:num->V`] GINFER_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `tf:kexpr`; `EForall S0 B`;
    `phi:kname->num`; `rho:num->V`] GRED_AT) [ST_ISTY_NE_PT] THEN
  SUBGOAL_THEN `interp S cval env f1 phi rho = interp S cval env f2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma f1 f2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[GFN_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env f1 phi rho) (st_piV S (interp S cval env S0 phi rho) (\x. interp S cval env B phi (vpush x rho))) /\
    st_mem S (interp S cval env f2 phi rho) (st_piV S (interp S cval env S0 phi rho) (\x. interp S cval env B phi (vpush x rho)))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env f1 phi rho) (interp S cval env tf phi rho)` THEN ASM_REWRITE_TAC[interp] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env a1 phi rho) (interp S cval env S0 phi rho) /\
    st_mem S (interp S cval env a2 phi rho) (interp S cval env S0 phi rho)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GAPP_DOMAIN THEN MAP_EVERY EXISTS_TAC [`f1:kexpr`; `\x:V. interp S cval env B phi (vpush x rho)`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC GAPP_DOMAIN THEN MAP_EVERY EXISTS_TAC [`f2:kexpr`; `\x:V. interp S cval env B phi (vpush x rho)`] THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall S0 B) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env a1 phi rho = interp S cval env a2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqInSem S cval env Gamma S0 a1 a2` THEN REWRITE_TAC[GDefEqInSem] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp]);;

let () = Printf.printf "[GRADED KERNEL] GRED_APPSPINE_SOUND\n%!";;
let GRED_APPSPINE_SOUND = prove
 (`!args S cval env Gamma f f'.
     GRedSem S cval env Gamma f f'
     ==> GRedSem S cval env Gamma (mkAppN f args) (mkAppN f' args)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC GRED_APPFN_SOUND THEN ASM_REWRITE_TAC[]);;

let () = Printf.printf "[GRADED KERNEL] GRED_NATLIT_SOUND\n%!";;
let GRED_NATLIT_SOUND = prove
 (`!S cval env Gamma n T.
     GInferSem S cval env Gamma (natLitToConstructor n) T
     ==> GRedSem S cval env Gamma (ELit (LitNat n)) (natLitToConstructor n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GInferSem; GRedSem; GradedDenoted; WellDenoted_lit; interp; interp_lit] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (natLitToConstructor n) phi rho` ASSUME_TAC THENL
  [ASM_MESON_TAC[];
   ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`n:num`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_NATLIT_OF_WF) THEN
   MP_TAC (ISPECL [`natLitToConstructor n`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
   ASM_SIMP_TAC[GRADED_STRUCTURAL] THEN MESON_TAC[DENOTES_FUNCTIONAL]]);;

let () = Printf.printf "[GRADED KERNEL] GRED_STRLIT_SOUND\n%!";;
let GRED_STRLIT_SOUND = prove
 (`!S cval env Gamma s T.
     GInferSem S cval env Gamma (strLitToConstructor s) T
     ==> GRedSem S cval env Gamma (ELit (LitStr s)) (strLitToConstructor s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GInferSem; GRedSem; GradedDenoted; WellDenoted_lit; interp; interp_lit] THEN
  DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (strLitToConstructor s) phi rho` ASSUME_TAC THENL
  [ASM_MESON_TAC[];
   ASM_REWRITE_TAC[] THEN
   MP_TAC (ISPECL [`s:num list`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_STRLIT_OF_WF) THEN
   MP_TAC (ISPECL [`strLitToConstructor s`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
                   `phi:kname->num`; `rho:num->V`] DENOTES_OF_WELLDENOTED) THEN
   ASM_SIMP_TAC[GRADED_STRUCTURAL] THEN MESON_TAC[DENOTES_FUNCTIONAL]]);;

let graded_kernel_theorems = [
  "GEM_LEGACY",GEM_LEGACY;
  "GEM_TYPE",GEM_TYPE;
  "GEM_UNFOLD",GEM_UNFOLD;
  "ST_ISTY_NE_PT",ST_ISTY_NE_PT;
  "ST_ISTY_EQ_OF_NONPT",ST_ISTY_EQ_OF_NONPT;
  "GFN_NE_PT",GFN_NE_PT;
  "GRED_REFL_SOUND",GRED_REFL_SOUND;
  "GRED_TRANS_SOUND",GRED_TRANS_SOUND;
  "GRED_APPFN_SOUND",GRED_APPFN_SOUND;
  "GRED_ZETA_SOUND",GRED_ZETA_SOUND;
  "GRED_DELTA_SOUND",GRED_DELTA_SOUND;
  "GRED_BETA_SOUND",GRED_BETA_SOUND;
  "GINFER_BVAR_SOUND",GINFER_BVAR_SOUND;
  "GINFER_SORT_SOUND",GINFER_SORT_SOUND;
  "GINFER_CONST_SOUND",GINFER_CONST_SOUND;
  "GMEM_TYPEU_OF",GMEM_TYPEU_OF;
  "GINFER_AT",GINFER_AT;
  "GRED_AT",GRED_AT;
  "GINFER_APP_SOUND",GINFER_APP_SOUND;
  "GDEFEQ_REFL_SOUND",GDEFEQ_REFL_SOUND;
  "GDEFEQ_SYMM_SOUND",GDEFEQ_SYMM_SOUND;
  "GDEFEQ_REDL_SOUND",GDEFEQ_REDL_SOUND;
  "GAPP_SLOT",GAPP_SLOT;
  "GDEFEQ_APP_SOUND",GDEFEQ_APP_SOUND;
  "GINFER_LAM_SOUND",GINFER_LAM_SOUND;
  "GINFER_PI_SOUND",GINFER_PI_SOUND;
  "GINFER_LETE_SOUND",GINFER_LETE_SOUND;
  "GINFER_LITNAT_SOUND",GINFER_LITNAT_SOUND;
  "GINFER_LITSTR_SOUND",GINFER_LITSTR_SOUND;
  "GDEFEQIN_OF_SOUND",GDEFEQIN_OF_SOUND;
  "GDEFEQIN_SYMM_SOUND",GDEFEQIN_SYMM_SOUND;
  "GDEFEQ_PI_SOUND",GDEFEQ_PI_SOUND;
  "GDEFEQ_LAM_SOUND",GDEFEQ_LAM_SOUND;
  "GDEFEQ_SORT_SOUND",GDEFEQ_SORT_SOUND;
  "GDEFEQ_CONST_SOUND",GDEFEQ_CONST_SOUND;
  "GDEFEQ_PROOFIRREL_SOUND",GDEFEQ_PROOFIRREL_SOUND;
  "GAPP_DOMAIN",GAPP_DOMAIN;
  "GDEFEQ_APPIN_SOUND",GDEFEQ_APPIN_SOUND;
  "GRED_APPSPINE_SOUND",GRED_APPSPINE_SOUND;
  "GRED_NATLIT_SOUND",GRED_NATLIT_SOUND;
  "GRED_STRLIT_SOUND",GRED_STRLIT_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[GRADED KERNEL VERIFIED] %s\n%!" name) graded_kernel_theorems;;
