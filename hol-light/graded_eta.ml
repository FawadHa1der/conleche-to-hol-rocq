(* Graded lambda and eta rules, including Prop/constant-body branches. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Set_model_ops;;
let INTERP_LAM_EQ = List.nth (CONJUNCTS interp) 5;;
let ST_LAMV_EXISTS_NONPT = prove
 (`!S A fn. SetTheory S /\ ~(st_lamV S A fn = st_pt S) ==> ?x. st_mem S x A /\ ~(fn x = st_pt S)`,
  MESON_TAC[ST_LAMV_TRUE]);;
let ST_LAMV_PROP_NONPT = prove
 (`!S A fn x. SetTheory S /\ st_mem S A (st_univ S 0) /\ ~(st_lamV S A fn = st_pt S) /\ st_mem S x A
    ==> ~(fn x = st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `A:V`; `fn:V->V`] ST_LAMV_EXISTS_NONPT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:V` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:st_ops`; `A:V`] ST_MEM_UNIV_ZERO) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let ST_LAMV_ETA = prove
 (`!S A B f. SetTheory S /\ st_mem S f (st_piV S A B) /\ (!x. st_mem S x A ==> st_IsTy S (B x))
    ==> st_lamV S A (\x. st_app S f x) = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[ST_LAMV_CORE; st_app] THEN
  MATCH_MP_TAC C_LAMV_ETA THEN EXISTS_TAC `B:V->V` THEN
  ASM_SIMP_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM ST_PIV_CORE; GSYM ST_ISTY_CORE]);;
let () = Printf.printf "[GRADED ETA] GLAM_IN_PIV\n%!";;
let GLAM_IN_PIV = prove
 (`!S cval env phi rho A b D E. SetTheory S /\ GradedDenoted S cval env (ELam A b) phi rho /\
    st_mem S (interp S cval env (ELam A b) phi rho) (st_piV S D E) /\
    ~(interp S cval env (ELam A b) phi rho = st_pt S) ==>
    interp S cval env A phi rho = D /\
    (!x. st_mem S x D ==> st_mem S (interp S cval env b phi (vpush x rho)) (E x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A b) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (ELam A b) phi rho) (st_piV S (interp S cval env A phi rho) B)` ASSUME_TAC THENL
   [REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env A phi rho = D` ASSUME_TAC THENL
   [MATCH_MP_TAC SPINE_PISET_DOMAIN THEN MAP_EVERY EXISTS_TAC
      [`S:st_ops`; `B:V->V`; `E:V->V`; `interp S cval env (ELam A b) phi rho`] THEN
    ASM_MESON_TAC[SPINE_PIV_NONPT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `D:V`; `E:V->V`; `interp S cval env (ELam A b) phi rho`; `x:V`] ST_APP_MEM_PIV_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `st_app S (interp S cval env (ELam A b) phi rho) x = interp S cval env b phi (vpush x rho)` SUBST1_TAC THENL
   [REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_APP_LAMV_ALL THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]);;
let () = Printf.printf "[GRADED ETA] GDEFEQIN_LAM_SOUND\n%!";;
let GDEFEQIN_LAM_SOUND = prove
 (`!S cval env Gamma ty D E A1 b1 A2 b2. SetTheory S /\ GRedSem S cval env Gamma ty (EForall D E) /\
    GDefEqInSem S cval env (CONS A2 Gamma) E b1 b2 ==>
    GDefEqInSem S cval env Gamma ty (ELam A1 b1) (ELam A2 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqInSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env ty phi rho`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `ty:kexpr`; `EForall D E`;
    `phi:kname->num`; `rho:num->V`] GRED_AT) [ST_ISTY_NE_PT] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (ELam A1 b1) phi rho) (st_piV S (interp S cval env D phi rho) (\x. interp S cval env E phi (vpush x rho))) /\
    st_mem S (interp S cval env (ELam A2 b2) phi rho) (st_piV S (interp S cval env D phi rho) (\x. interp S cval env E phi (vpush x rho)))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env (ELam A1 b1) phi rho) (interp S cval env ty phi rho)` THEN
    UNDISCH_TAC `st_mem S (interp S cval env (ELam A2 b2) phi rho) (interp S cval env ty phi rho)` THEN
    ASM_REWRITE_TAC[interp] THEN MESON_TAC[]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `A1:kexpr`; `b1:kexpr`; `interp S cval env D phi rho`; `\x:V. interp S cval env E phi (vpush x rho)`] GLAM_IN_PIV) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `A2:kexpr`; `b2:kexpr`; `interp S cval env D phi rho`; `\x:V. interp S cval env E phi (vpush x rho)`] GLAM_IN_PIV) [] THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A2 b2) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall D E) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  UNDISCH_TAC `GDefEqInSem S cval env (CONS A2 Gamma) E b1 b2` THEN REWRITE_TAC[GDefEqInSem] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[]);;
let INTERP_LIFTN_ZERO_PUSH = prove
 (`!S cval env phi rho b x. interp S cval env (liftN 1 0 b) phi (vpush x rho) = interp S cval env b phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTERP_LIFTN] THEN MATCH_MP_TAC INTERP_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH]);;
let GRADED_LIFTN_ZERO_PUSH = prove
 (`!S cval env phi rho b x. GradedDenoted S cval env (liftN 1 0 b) phi (vpush x rho) <=> GradedDenoted S cval env b phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GRADED_LIFTN] THEN MATCH_MP_TAC GRADED_EXT THEN REWRITE_TAC[SHIFTE_ZERO_PUSH]);;
let GETA_APP_TYPED = prove
 (`!S cval env phi rho b x A B. SetTheory S /\ GradedDenoted S cval env b phi rho /\
    st_mem S (interp S cval env b phi rho) (st_piV S A B) /\ st_IsTy S A /\ st_mem S x A ==>
    GradedDenoted S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho) /\
    interp S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho) = st_app S (interp S cval env b phi rho) x /\
    st_mem S (interp S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho)) (B x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `vpush x (rho:num->V)`;
    `liftN 1 0 b`; `EBVar 0`; `A:V`; `B:V->V`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[GRADED_LIFTN_ZERO_PUSH; INTERP_LIFTN_ZERO_PUSH; CONJUNCT1 GradedDenoted; interp; vpush]);;
let VPUSH_AGREE_EXCEPT = prove
 (`!k:num. !x:V. !rho1 rho2:num->V. (!i. ~(i = k) ==> rho1 i = rho2 i) ==>
    !i. ~(i = SUC k) ==> vpush x rho1 i = vpush x rho2 i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[vpush; NOT_SUC; SUC_INJ]);;
let () = Printf.printf "[GRADED ETA] INTERP_NOT_USES_VAR\n%!";;
let INTERP_NOT_USES_VAR = prove
 (`!e S cval env phi k rho1 rho2. ~(usesVar k e) /\ (!i. ~(i = k) ==> rho1 i = rho2 i) ==>
    interp S cval env e phi rho1 = interp S cval env e phi rho2`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[usesVar; interp] THEN MESON_TAC[];
    REWRITE_TAC[interp]; REWRITE_TAC[interp]; REWRITE_TAC[interp];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[usesVar; DE_MORGAN_THM] THEN STRIP_TAC THEN REWRITE_TAC[interp] THEN
    BINOP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[usesVar; DE_MORGAN_THM] THEN STRIP_TAC THEN REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ST_LAMV_CONGR THEN REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VPUSH_AGREE_EXCEPT THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[usesVar; DE_MORGAN_THM] THEN STRIP_TAC THEN REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a0 phi rho1 = interp S cval env a0 phi rho2` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ST_PIV_CONGR THEN REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC VPUSH_AGREE_EXCEPT THEN ASM_REWRITE_TAC[]];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[usesVar; DE_MORGAN_THM] THEN STRIP_TAC THEN REWRITE_TAC[interp] THEN
    SUBGOAL_THEN `interp S cval env a1 phi rho1 = interp S cval env a1 phi rho2` SUBST1_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC VPUSH_AGREE_EXCEPT THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[interp];
    STRIP_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[usesVar; interp] THEN STRIP_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;
let INTERP_USES_VAR_ZERO = prove
 (`!S cval env phi b x y rho. ~(usesVar 0 b) ==>
    interp S cval env b phi (vpush x rho) = interp S cval env b phi (vpush y rho)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTERP_NOT_USES_VAR THEN EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[] THEN INDUCT_TAC THEN REWRITE_TAC[vpush; NOT_SUC]);;
let GLAM_CONST_BODY_NONPT = prove
 (`!S cval env phi rho A b x. SetTheory S /\ ~(usesVar 0 b) /\
    ~(interp S cval env (ELam A b) phi rho = st_pt S) ==> ~(interp S cval env b phi (vpush x rho) = st_pt S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `interp S cval env A phi rho`; `\y:V. interp S cval env b phi (vpush y rho)`] ST_LAMV_EXISTS_NONPT) THEN
  ASM_REWRITE_TAC[GSYM INTERP_LAM_EQ] THEN DISCH_THEN(X_CHOOSE_THEN `y:V` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `b:kexpr`; `x:V`; `y:V`; `rho:num->V`] INTERP_USES_VAR_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[GRADED ETA] GDEFEQ_LAMCONST_SOUND\n%!";;
let GDEFEQ_LAMCONST_SOUND = prove
 (`!S cval env Gamma A1 b1 A2 b2. SetTheory S /\ GDefEqSem S cval env Gamma A1 A2 /\
    GDefEqSem S cval env (CONS A2 Gamma) b1 b2 /\ ~(usesVar 0 b1) /\ ~(usesVar 0 b2) ==>
    GDefEqSem S cval env Gamma (ELam A1 b1) (ELam A2 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A2 b2) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma A1 A2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  UNDISCH_TAC `GDefEqSem S cval env (CONS A2 Gamma) b1 b2` THEN REWRITE_TAC[GDefEqSem] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSAT_CONS]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    MATCH_MP_TAC GLAM_CONST_BODY_NONPT THEN EXISTS_TAC `A1:kexpr` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GLAM_CONST_BODY_NONPT THEN EXISTS_TAC `A2:kexpr` THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[GRADED ETA] GDEFEQ_LAMPROP_SOUND\n%!";;
let GDEFEQ_LAMPROP_SOUND = prove
 (`!S cval env Gamma A1 b1 A2 b2 s u. SetTheory S /\ GDefEqSem S cval env Gamma A1 A2 /\
    GDefEqSem S cval env (CONS A2 Gamma) b1 b2 /\ GInferSem S cval env Gamma A2 s /\
    GRedSem S cval env Gamma s (ESort u) /\ Level_isEquiv u LZero ==>
    GDefEqSem S cval env Gamma (ELam A1 b1) (ELam A2 b2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Level_eval phi u = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:klevel`; `LZero`; `phi:kname->num`] LEVEL_ISEQUIV_SOUND) THEN ASM_REWRITE_TAC[LEVEL_EVAL]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `A2:kexpr`; `s:kexpr`; `u:klevel`;
    `phi:kname->num`; `rho:num->V`] GMEM_TYPEU_OF) [st_typeU] THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A2 b2) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A1 phi rho = interp S cval env A2 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma A1 A2` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  UNDISCH_TAC `GDefEqSem S cval env (CONS A2 Gamma) b1 b2` THEN REWRITE_TAC[GDefEqSem] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSAT_CONS]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A1 phi rho`;
      `\y:V. interp S cval env b1 phi (vpush y rho)`; `x:V`] ST_LAMV_PROP_NONPT)) THEN ASM_REWRITE_TAC[GSYM INTERP_LAM_EQ] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A2 phi rho`;
      `\y:V. interp S cval env b2 phi (vpush y rho)`; `x:V`] ST_LAMV_PROP_NONPT)) THEN ASM_REWRITE_TAC[GSYM INTERP_LAM_EQ]]);;
let () = Printf.printf "[GRADED ETA] GDEFEQIN_ETA_SOUND\n%!";;
let GDEFEQIN_ETA_SOUND = prove
 (`!S cval env Gamma ty D E A1 b1 b. SetTheory S /\ GRedSem S cval env Gamma ty (EForall D E) /\
    GDefEqInSem S cval env (CONS A1 Gamma) E b1 (EApp (liftN 1 0 b) (EBVar 0)) ==>
    GDefEqInSem S cval env Gamma ty (ELam A1 b1) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqInSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env ty phi rho`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `ty:kexpr`; `EForall D E`;
    `phi:kname->num`; `rho:num->V`] GRED_AT) [ST_ISTY_NE_PT] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env (ELam A1 b1) phi rho) (st_piV S (interp S cval env D phi rho) (\x. interp S cval env E phi (vpush x rho))) /\
    st_mem S (interp S cval env b phi rho) (st_piV S (interp S cval env D phi rho) (\x. interp S cval env E phi (vpush x rho)))` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env (ELam A1 b1) phi rho) (interp S cval env ty phi rho)` THEN
    UNDISCH_TAC `st_mem S (interp S cval env b phi rho) (interp S cval env ty phi rho)` THEN
    ASM_REWRITE_TAC[interp] THEN MESON_TAC[]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `A1:kexpr`; `b1:kexpr`; `interp S cval env D phi rho`; `\x:V. interp S cval env E phi (vpush x rho)`] GLAM_IN_PIV) [] THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall D E) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `st_lamV S (interp S cval env D phi rho) (\x. st_app S (interp S cval env b phi rho) x)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
    g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
      `b:kexpr`; `x:V`; `interp S cval env D phi rho`; `\x:V. interp S cval env E phi (vpush x rho)`] GETA_APP_TYPED) [] THEN
    SUBGOAL_THEN `interp S cval env b1 phi (vpush x rho) =
      interp S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho)` ASSUME_TAC THENL
     [UNDISCH_TAC `GDefEqInSem S cval env (CONS A1 Gamma) E b1 (EApp (liftN 1 0 b) (EBVar 0))` THEN
      REWRITE_TAC[GDefEqInSem] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSAT_CONS] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    MATCH_MP_TAC ST_LAMV_ETA THEN EXISTS_TAC `\x:V. interp S cval env E phi (vpush x rho)` THEN ASM_SIMP_TAC[]]);;
let () = Printf.printf "[GRADED ETA] GETA_TYPE_VIEW\n%!";;
let GETA_TYPE_VIEW = prove
 (`!S cval env Gamma phi rho b tb A2 B A1. SetTheory S /\ GInferSem S cval env Gamma b tb /\
    GRedSem S cval env Gamma tb (EForall A2 B) /\ GDefEqSem S cval env Gamma A2 A1 /\ GSat S cval env Gamma phi rho /\
    GradedDenoted S cval env A1 phi rho /\ st_IsTy S (interp S cval env A1 phi rho) ==>
    GradedDenoted S cval env b phi rho /\
    st_mem S (interp S cval env b phi rho) (st_piV S (interp S cval env A1 phi rho) (\x. interp S cval env B phi (vpush x rho))) /\
    (!x. st_mem S x (interp S cval env A1 phi rho) ==>
      GradedDenoted S cval env B phi (vpush x rho) /\ st_IsTy S (interp S cval env B phi (vpush x rho))) /\
    st_lamV S (interp S cval env A1 phi rho) (\x. st_app S (interp S cval env b phi rho) x) = interp S cval env b phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `b:kexpr`; `tb:kexpr`;
    `phi:kname->num`; `rho:num->V`] GINFER_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `tb:kexpr`; `EForall A2 B`;
    `phi:kname->num`; `rho:num->V`] GRED_AT) [ST_ISTY_NE_PT] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EForall A2 B) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env A2 phi rho = interp S cval env A1 phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env Gamma A2 A1` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `st_mem S (interp S cval env b phi rho) (st_piV S (interp S cval env A1 phi rho) (\x. interp S cval env B phi (vpush x rho)))` ASSUME_TAC THENL
   [UNDISCH_TAC `st_mem S (interp S cval env b phi rho) (interp S cval env tb phi rho)` THEN ASM_REWRITE_TAC[interp]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC ST_LAMV_ETA THEN EXISTS_TAC `\x:V. interp S cval env B phi (vpush x rho)` THEN ASM_MESON_TAC[]);;
let () = Printf.printf "[GRADED ETA] GDEFEQ_ETA_SOUND\n%!";;
let GDEFEQ_ETA_SOUND = prove
 (`!S cval env Gamma A1 b1 b tb A2 B t1. SetTheory S /\ GInferSem S cval env Gamma b tb /\
    GRedSem S cval env Gamma tb (EForall A2 B) /\ GDefEqSem S cval env Gamma A2 A1 /\
    GDefEqSem S cval env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) /\
    GInferSem S cval env (CONS A1 Gamma) b1 t1 /\ GDefEqSem S cval env (CONS A1 Gamma) t1 B ==>
    GDefEqSem S cval env Gamma (ELam A1 b1) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `phi:kname->num`; `rho:num->V`;
    `b:kexpr`; `tb:kexpr`; `A2:kexpr`; `B:kexpr`; `A1:kexpr`] GETA_TYPE_VIEW) [] THEN
  TRANS_TAC EQ_TRANS `st_lamV S (interp S cval env A1 phi rho) (\x. st_app S (interp S cval env b phi rho) x)` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS A1 Gamma) phi (vpush x rho)` ASSUME_TAC THENL [ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `CONS (A1:kexpr) Gamma`; `b1:kexpr`; `t1:kexpr`;
    `phi:kname->num`; `vpush x (rho:num->V)`] GINFER_AT) [] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `b:kexpr`; `x:V`; `interp S cval env A1 phi rho`; `\x:V. interp S cval env B phi (vpush x rho)`] GETA_APP_TYPED) [] THEN
  SUBGOAL_THEN `interp S cval env t1 phi (vpush x rho) = interp S cval env B phi (vpush x rho)` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env (CONS A1 Gamma) t1 B` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[ST_ISTY_NE_PT]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env b1 phi (vpush x rho) = interp S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC ST_ISTY_EQ_OF_NONPT THEN MAP_EVERY EXISTS_TAC [`S:st_ops`; `interp S cval env B phi (vpush x rho)`] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
      UNDISCH_TAC `GDefEqSem S cval env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0))` THEN REWRITE_TAC[GDefEqSem] THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[]]);;
let () = Printf.printf "[GRADED ETA] GDEFEQ_ETAPROP_SOUND\n%!";;
let GDEFEQ_ETAPROP_SOUND = prove
 (`!S cval env Gamma A1 b1 b tb A2 B s u. SetTheory S /\ GInferSem S cval env Gamma b tb /\
    GRedSem S cval env Gamma tb (EForall A2 B) /\ GDefEqSem S cval env Gamma A2 A1 /\
    GDefEqSem S cval env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0)) /\
    GInferSem S cval env Gamma A1 s /\ GRedSem S cval env Gamma s (ESort u) /\ Level_isEquiv u LZero ==>
    GDefEqSem S cval env Gamma (ELam A1 b1) b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GDefEqSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Level_eval phi u = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:klevel`; `LZero`; `phi:kname->num`] LEVEL_ISEQUIV_SOUND) THEN ASM_REWRITE_TAC[LEVEL_EVAL]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `A1:kexpr`; `s:kexpr`; `u:klevel`;
    `phi:kname->num`; `rho:num->V`] GMEM_TYPEU_OF) [st_typeU] THEN
  UNDISCH_TAC `GradedDenoted S cval env (ELam A1 b1) phi rho` THEN GEN_REWRITE_TAC LAND_CONV [GradedDenoted] THEN STRIP_TAC THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `Gamma:kexpr list`; `phi:kname->num`; `rho:num->V`;
    `b:kexpr`; `tb:kexpr`; `A2:kexpr`; `B:kexpr`; `A1:kexpr`] GETA_TYPE_VIEW) [] THEN
  TRANS_TAC EQ_TRANS `st_lamV S (interp S cval env A1 phi rho) (\x. st_app S (interp S cval env b phi rho) x)` THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `GSat S cval env (CONS A1 Gamma) phi (vpush x rho)` ASSUME_TAC THENL [ASM_REWRITE_TAC[GSAT_CONS]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `b:kexpr`; `x:V`; `interp S cval env A1 phi rho`; `\x:V. interp S cval env B phi (vpush x rho)`] GETA_APP_TYPED) [] THEN
  SUBGOAL_THEN `~(interp S cval env b1 phi (vpush x rho) = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A1 phi rho`;
      `\y:V. interp S cval env b1 phi (vpush y rho)`; `x:V`] ST_LAMV_PROP_NONPT)) THEN
    ASM_REWRITE_TAC[GSYM INTERP_LAM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(st_app S (interp S cval env b phi rho) x = st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `interp S cval env A1 phi rho`;
      `\y:V. st_app S (interp S cval env b phi rho) y`; `x:V`] ST_LAMV_PROP_NONPT)) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env b1 phi (vpush x rho) = interp S cval env (EApp (liftN 1 0 b) (EBVar 0)) phi (vpush x rho)` ASSUME_TAC THENL
   [UNDISCH_TAC `GDefEqSem S cval env (CONS A1 Gamma) b1 (EApp (liftN 1 0 b) (EBVar 0))` THEN REWRITE_TAC[GDefEqSem] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_MESON_TAC[]]);;

let graded_eta_theorems = [
  "ST_LAMV_EXISTS_NONPT",ST_LAMV_EXISTS_NONPT;
  "ST_LAMV_PROP_NONPT",ST_LAMV_PROP_NONPT;
  "ST_LAMV_ETA",ST_LAMV_ETA;
  "GLAM_IN_PIV",GLAM_IN_PIV;
  "GDEFEQIN_LAM_SOUND",GDEFEQIN_LAM_SOUND;
  "INTERP_LIFTN_ZERO_PUSH",INTERP_LIFTN_ZERO_PUSH;
  "GRADED_LIFTN_ZERO_PUSH",GRADED_LIFTN_ZERO_PUSH;
  "GETA_APP_TYPED",GETA_APP_TYPED;
  "VPUSH_AGREE_EXCEPT",VPUSH_AGREE_EXCEPT;
  "INTERP_NOT_USES_VAR",INTERP_NOT_USES_VAR;
  "INTERP_USES_VAR_ZERO",INTERP_USES_VAR_ZERO;
  "GLAM_CONST_BODY_NONPT",GLAM_CONST_BODY_NONPT;
  "GDEFEQ_LAMCONST_SOUND",GDEFEQ_LAMCONST_SOUND;
  "GDEFEQ_LAMPROP_SOUND",GDEFEQ_LAMPROP_SOUND;
  "GDEFEQIN_ETA_SOUND",GDEFEQIN_ETA_SOUND;
  "GETA_TYPE_VIEW",GETA_TYPE_VIEW;
  "GDEFEQ_ETA_SOUND",GDEFEQ_ETA_SOUND;
  "GDEFEQ_ETAPROP_SOUND",GDEFEQ_ETAPROP_SOUND;
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[GRADED ETA VERIFIED] %s\n%!" name) graded_eta_theorems;;
