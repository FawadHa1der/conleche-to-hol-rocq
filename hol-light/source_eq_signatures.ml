(* Graded readings of the pinned Eq signatures, including its proof motive. *)
open Con_leche;;
open Set_model_eq;;
open Spine_model;;
open Nat_plain_rules;;
open Quot_rule_graded;;
let SOURCE_EQ_SYNTAX = prove
 (`(!u. e_eqConst u=q_eqConst u) /\ (!f a b. e_ap2 f a b=q_ap2 f a b) /\
   (!f a b c. e_ap3 f a b c=q_ap3 f a b c)`,
  REWRITE_TAC[e_eqConst; q_eqConst; e_ap2; q_ap2; e_ap3; q_ap3]);;
let SOURCE_EQ_TYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S ==> GradedDenoted S cval env eqType phi rho`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[eqType] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[GradedDenoted; interp; ST_ISTY_TYPEU] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  ASM_SIMP_TAC[GradedDenoted; interp; ONE; vpush; ST_ISTY_TYPEU; ST_ISTY_PIV]);;
let SOURCE_EQ_REFL_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI ==>
    GradedDenoted S cval env e_reflType phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[e_reflType] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[QUOT_SORT_GRADED; interp; ST_ISTY_TYPEU; e_u; LEVEL_EVAL] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  ASM_SIMP_TAC[interp; ST_ISTY_PIV] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_REWRITE_TAC[CONJUNCT1 GradedDenoted; interp; vpush] THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_EQ_SYNTAX] THEN MATCH_MP_TAC QUOT_EQ_APP_GRADED THEN
  ASM_REWRITE_TAC[e_u; LEVEL_EVAL; CONJUNCT1 GradedDenoted; interp; ONE; vpush]);;
let SOURCE_EQ_MOTIVE_GRADED = prove
 (`!S env cval phi rho a x. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName=SOME eqCI /\
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S x a ==>
    GradedDenoted S cval env e_recMotive phi (vpush x (vpush a rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `st_IsTy S a` ASSUME_TAC THENL [ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]; ALL_TAC] THEN
  REWRITE_TAC[e_recMotive] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_REWRITE_TAC[CONJUNCT1 GradedDenoted; interp; ONE; vpush] THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[interp; ST_ISTY_PIV] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
      `vpush y (vpush x (vpush a (rho:num->V)))`;`e_u`;`EBVar 2`;`EBVar 1`;`EBVar 0`] QUOT_EQ_APP_GRADED) THEN
    ASM_REWRITE_TAC[e_u; LEVEL_EVAL; CONJUNCT1 GradedDenoted; interp; num_CONV `2`; ONE; vpush; GSYM SOURCE_EQ_SYNTAX] THEN MESON_TAC[];
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`phi:kname->num`;
        `vpush y (vpush x (vpush a (rho:num->V)))`;`e_u`;`EBVar 2`;`EBVar 1`;`EBVar 0`] QUOT_EQ_APP_GRADED) THEN
      ASM_REWRITE_TAC[e_u; LEVEL_EVAL; CONJUNCT1 GradedDenoted; interp; num_CONV `2`; ONE; vpush; GSYM SOURCE_EQ_SYNTAX] THEN MESON_TAC[];
      ASM_SIMP_TAC[GradedDenoted; interp; ST_ISTY_TYPEU]]]);;
let SOURCE_EQ_MOTIVE_INTERP = prove
 (`!S env cval phi rho a x. SetTheory S /\ Env_find env eqName=SOME eqCI /\
    (!psi. cval eqName psi=c_eqV (st_core S) (psi uParamName)) /\
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S x a ==>
    interp S cval env e_recMotive phi (vpush x (vpush a rho))=c_eqMotiveSpace (st_core S) (phi u1ParamName) a x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[e_recMotive; e_ap3; e_ap2; interp; num_CONV `2`; ONE; vpush] THEN
  ASM_SIMP_TAC[E_EQCONST_INTERP; e_u; e_u1; LEVEL_EVAL] THEN
  REWRITE_TAC[c_eqMotiveSpace] THEN ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_univ; GSYM st_typeU] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[E_EQ_APP]);;
let SOURCE_EQV_ISTY = prove
 (`!S (x:V) y. SetTheory S ==> st_IsTy S (c_eqv (st_core S) x y)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `0` THEN
  ASM_REWRITE_TAC[st_mem; st_typeU; st_univ] THEN MATCH_MP_TAC C_EQV_MEM_ZERO THEN ASM_REWRITE_TAC[GSYM SET_THEORY]);;
let SOURCE_EQ_MOTIVE_SPACE = prove
 (`!S v a (x:V). SetTheory S ==> c_eqMotiveSpace (st_core S) v a x =
    st_piV S a (\y. st_piV S (c_eqv (st_core S) x y) (\h. st_typeU S v))`,
  SIMP_TAC[c_eqMotiveSpace; ST_PIV_CORE; st_typeU; st_univ]);;
let SOURCE_EQ_MOTIVE_APP = prove
 (`!S env cval phi rho m y h a x v. SetTheory S /\ st_IsTy S a /\
    GradedDenoted S cval env m phi rho /\ GradedDenoted S cval env y phi rho /\ GradedDenoted S cval env h phi rho /\
    st_mem S (interp S cval env m phi rho) (c_eqMotiveSpace (st_core S) v a x) /\
    st_mem S (interp S cval env y phi rho) a /\ st_mem S (interp S cval env h phi rho) (c_eqv (st_core S) x (interp S cval env y phi rho)) ==>
    GradedDenoted S cval env (e_ap2 m y h) phi rho /\ st_IsTy S (interp S cval env (e_ap2 m y h) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `m:kexpr`;`y:kexpr`;`a:V`;`\y:V. st_piV S (c_eqv (st_core S) x y) (\h:V. st_typeU S v)`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[GSYM SOURCE_EQ_MOTIVE_SPACE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `EApp m y`;`h:kexpr`;`c_eqv (st_core S) x (interp S cval env y phi rho)`;`\h:V. st_typeU S v`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[SOURCE_EQV_ISTY; e_ap2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[e_ap2] THEN
  MATCH_MP_TAC ST_ISTY_OF_MEM_TYPEU THEN EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]);;
let SOURCE_EQ_REFL_APP = prove
 (`!S env cval phi rho a x u. SetTheory S /\ Env_find env eqReflName=SOME e_reflRaw /\
    (!psi. cval eqReflName psi=st_pt S) /\ GradedDenoted S cval env a phi rho /\ GradedDenoted S cval env x phi rho /\
    st_mem S (interp S cval env a phi rho) (st_typeU S (Level_eval phi u)) /\
    st_mem S (interp S cval env x phi rho) (interp S cval env a phi rho) ==>
    GradedDenoted S cval env (e_ap2 (e_reflConst u) a x) phi rho /\
    st_mem S (interp S cval env (e_ap2 (e_reflConst u) a x) phi rho)
      (c_eqv (st_core S) (interp S cval env x phi rho) (interp S cval env x phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `e_reflConst u`;`a:kexpr`;`st_typeU S (Level_eval phi u)`;`\a:V. st_piV S a (\x:V. c_eqv (st_core S) x x)`] GRADED_APP_MEM) THEN
  ASM_SIMP_TAC[E_REFLCONST_INTERP; ST_ISTY_TYPEU] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[e_reflConst; GradedDenoted; injectivity "option"; UNWIND_THM1; e_reflRaw; toConstantVal; cv_lparams; LENGTH];
      ASM_SIMP_TAC[st_mem; st_pt; ST_PIV_CORE; st_typeU; st_univ] THEN
      MATCH_MP_TAC(REWRITE_RULE[c_eqReflV] C_EQREFLV_MEM) THEN ASM_REWRITE_TAC[GSYM SET_THEORY]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
    `EApp (e_reflConst u) a`;`x:kexpr`;`interp S cval env a phi rho`;`\x:V. c_eqv (st_core S) x x`] GRADED_APP_MEM) THEN
  ASM_REWRITE_TAC[e_ap2] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[ST_ISTY_OF_MEM_TYPEU]);;
let source_eq_signatures_theorems = [
 "SOURCE_EQ_SYNTAX",SOURCE_EQ_SYNTAX;
 "SOURCE_EQ_TYPE_GRADED",SOURCE_EQ_TYPE_GRADED;
 "SOURCE_EQ_REFL_GRADED",SOURCE_EQ_REFL_GRADED;
 "SOURCE_EQ_MOTIVE_GRADED",SOURCE_EQ_MOTIVE_GRADED;
 "SOURCE_EQ_MOTIVE_INTERP",SOURCE_EQ_MOTIVE_INTERP;
 "SOURCE_EQV_ISTY",SOURCE_EQV_ISTY;
 "SOURCE_EQ_MOTIVE_SPACE",SOURCE_EQ_MOTIVE_SPACE;
 "SOURCE_EQ_MOTIVE_APP",SOURCE_EQ_MOTIVE_APP;
 "SOURCE_EQ_REFL_APP",SOURCE_EQ_REFL_APP];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE EQ SIGNATURES VERIFIED] %s\n%!" name) source_eq_signatures_theorems;;
