(* Nat instances of persistent, value-level plain constructor contracts. *)
open Con_leche;;
open Spine_model;;
open Recursor_transfer;;
open Plain_rule;;
open Nat_iota;;
open Set_model_nat;;
let GRADED_FORALL_PAIR = prove
 (`!S cval env phi rho A B. SetTheory S /\ GradedDenoted S cval env A phi rho /\
    st_IsTy S (interp S cval env A phi rho) /\
    (!x. st_mem S x (interp S cval env A phi rho) ==> GradedDenoted S cval env B phi (vpush x rho) /\
      st_IsTy S (interp S cval env B phi (vpush x rho)))
    ==> GradedDenoted S cval env (EForall A B) phi rho /\
      st_IsTy S (interp S cval env (EForall A B) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_ISTY_PIV]]);;
let () = Printf.printf "[NAT PLAIN RULE] NAT_REC_TYPE_GRADED\n%!";;
let NAT_REC_TYPE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> GradedDenoted S cval env n_recType phi rho /\ st_IsTy S (interp S cval env n_recType phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[n_recType] THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[NAT_MOTIVE_GRADED; NAT_MOTIVE_INTERP; ST_NAT_SPACES_ISTY] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush m (rho:num->V)`; `EBVar 0`; `EConst natZeroName []`; `(phi:kname->num) uParamName`] NAT_MOTIVE_APP_GRADED)
    [NAT_CONSTS_GRADED; NAT_ZERO_INTERP; ST_NAT_ZERO_MEM; CONJUNCT1 GradedDenoted; interp; vpush] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[NAT_ZERO_BINDER_INTERP] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush z (vpush m (rho:num->V))`; `(phi:kname->num) uParamName`] NAT_STEP_GRADED) [ONE; vpush] THEN
  MATCH_MP_TAC GRADED_FORALL_PAIR THEN ASM_SIMP_TAC[NAT_STEP_INTERP; ST_NAT_SPACES_ISTY; ONE; vpush] THEN
  X_GEN_TAC `s:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_FORALL_PAIR THEN
  ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_NATT_INTERP; ST_NAT_ISTY] THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC NAT_MOTIVE_APP_GRADED THEN EXISTS_TAC `(phi:kname->num) uParamName` THEN
  ASM_SIMP_TAC[GradedDenoted; interp; num_CONV `3`; num_CONV `2`; ONE; vpush]);;
let TELEFIT_FORALL_CONS_INV = prove
 (`!S cval env phi rho A B a xs rest. teleFit S cval env phi rho (EForall A B) (CONS a xs) rest
    ==> st_mem S a (interp S cval env A phi rho) /\ teleFit S cval env phi (vpush a rho) B xs rest`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [teleFit_CASES] THEN
  REWRITE_TAC[distinctness "list"; injectivity "list"; injectivity "kexpr"; UNWIND_THM1; UNWIND_THM2] THEN MESON_TAC[]);;
let () = Printf.printf "[NAT PLAIN RULE] NAT_REC_FIT_DOMAINS\n%!";;
let NAT_REC_FIT_DOMAINS = prove
 (`!S env cval phi rho m z s major rest. SetTheory S /\ NatInterpretation S env cval /\
    teleFit S cval env phi rho n_recType [m;z;s;major] rest ==>
    st_mem S m (c_natMotiveSpace (st_core S) (phi uParamName)) /\
    st_mem S z (st_app S m (st_empty S)) /\ st_mem S s (c_natStepSpace (st_core S) m) /\ st_mem S major (st_omega S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `teleFit S cval env phi rho n_recType [m;z;s;major] rest` THEN REWRITE_TAC[n_recType] THEN
  DISCH_THEN (MP_TAC o MATCH_MP TELEFIT_FORALL_CONS_INV) THEN ASM_SIMP_TAC[NAT_MOTIVE_INTERP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TELEFIT_FORALL_CONS_INV) THEN
  ASM_SIMP_TAC[NAT_ZERO_BINDER_INTERP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TELEFIT_FORALL_CONS_INV) THEN
  ASM_SIMP_TAC[NAT_STEP_INTERP; ONE; vpush] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TELEFIT_FORALL_CONS_INV) THEN ASM_SIMP_TAC[NAT_NATT_INTERP]);;
let RULE_LENGTH_THREE = prove
 (`!xs:A list. LENGTH xs = 3 ==> ?a b c. xs = [a;b;c]`,
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; ONE; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let RULE_LENGTH_ONE = prove
 (`!xs:A list. LENGTH xs = 1 ==> ?a. xs = [a]`,
  REWRITE_TAC[ONE; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;
let NAT_CTOR_TYPES_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval ==>
    GradedDenoted S cval env n_natT phi rho /\ GradedDenoted S cval env (EForall n_natT n_natT) phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[NAT_CONSTS_GRADED]; ALL_TAC] THEN
  MATCH_MP_TAC GRADED_FORALL_TYPED THEN ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_NATT_INTERP; ST_NAT_ISTY]);;
let () = Printf.printf "[NAT PLAIN RULE] NAT_ZERO_PLAIN_LAW\n%!";;
let NAT_ZERO_PLAIN_LAW = prove
 (`!S env cval phi. SetTheory S /\ NatInterpretation S env cval ==>
    PlainRuleLaw S cval env phi n_recType n_natT nat_zeroRhs
      (c_natRecV (st_core S) (phi uParamName)) (st_empty S) (nat_zeroTower S (phi uParamName)) 3 3 0 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PlainRuleLaw] THEN
  ASM_SIMP_TAC[NAT_REC_TYPE_GRADED; NAT_CONSTS_GRADED; NAT_ZERO_RHS_GRADED_TYPED; NAT_ZERO_RHS_INTERP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `xs:V list` RULE_LENGTH_THREE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:V` (X_CHOOSE_THEN `z:V` (X_CHOOSE_THEN `s:V` SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `ys:V list = []` SUBST_ALL_TAC THENL [ASM_MESON_TAC[ADD_CLAUSES; LENGTH_EQ_NIL]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; spine_apps]) THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`; `rho:num->V`;
    `m:V`; `z:V`; `s:V`; `st_empty S`; `restR:V`] NAT_REC_FIT_DOMAINS) [] THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; ONE; rule_take; rule_drop; APPEND; spine_apps] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NAT_ZERO_RULE_EQUATION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NAT_ZERO_TOWER_SLOTS THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[NAT PLAIN RULE] NAT_SUCC_PLAIN_LAW\n%!";;
let NAT_SUCC_PLAIN_LAW = prove
 (`!S env cval phi. SetTheory S /\ NatInterpretation S env cval ==>
    PlainRuleLaw S cval env phi n_recType (EForall n_natT n_natT) nat_succRhs
      (c_natRecV (st_core S) (phi uParamName)) (c_natSuccV (st_core S)) (nat_succTower S (phi uParamName)) 3 3 0 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PlainRuleLaw] THEN
  ASM_SIMP_TAC[NAT_REC_TYPE_GRADED; NAT_CTOR_TYPES_GRADED; NAT_SUCC_RHS_GRADED_TYPED; NAT_SUCC_RHS_INTERP] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `xs:V list` RULE_LENGTH_THREE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:V` (X_CHOOSE_THEN `z:V` (X_CHOOSE_THEN `s:V` SUBST_ALL_TAC))) THEN
  MP_TAC(ISPEC `ys:V list` RULE_LENGTH_ONE) THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:V` SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND; spine_apps]) THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`; `rho:num->V`;
    `m:V`; `z:V`; `s:V`; `st_app S (c_natSuccV (st_core S)) n`; `restR:V`] NAT_REC_FIT_DOMAINS) [] THEN
  nat_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `n_natT`; `n_natT`; `n:V`; `[]:V list`; `restC:V`] TELEFIT_FORALL_CONS_INV) [NAT_NATT_INTERP] THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; ONE; rule_take; rule_drop; APPEND; spine_apps] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NAT_SUCC_RULE_EQUATION THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NAT_SUCC_TOWER_SLOTS THEN ASM_REWRITE_TAC[]]);;
let NAT_INSTALLED_PLAIN_LAWS = prove
 (`!S env cval phi. SetTheory S ==>
    PlainRuleLaw S (n_recVal S cval) (n_installedEnv env) phi n_recType n_natT nat_zeroRhs
      (c_natRecV (st_core S) (phi uParamName)) (st_empty S) (nat_zeroTower S (phi uParamName)) 3 3 0 0 /\
    PlainRuleLaw S (n_recVal S cval) (n_installedEnv env) phi n_recType (EForall n_natT n_natT) nat_succRhs
      (c_natRecV (st_core S) (phi uParamName)) (c_natSuccV (st_core S)) (nat_succTower S (phi uParamName)) 3 3 0 1`,
  SIMP_TAC[NAT_ZERO_PLAIN_LAW; NAT_SUCC_PLAIN_LAW; NAT_INSTALLED_INTERPRETATION]);;
let nat_plain_rule_theorems = [
  "NAT_REC_TYPE_GRADED",NAT_REC_TYPE_GRADED; "NAT_REC_FIT_DOMAINS",NAT_REC_FIT_DOMAINS;
  "NAT_CTOR_TYPES_GRADED",NAT_CTOR_TYPES_GRADED; "NAT_ZERO_PLAIN_LAW",NAT_ZERO_PLAIN_LAW;
  "NAT_SUCC_PLAIN_LAW",NAT_SUCC_PLAIN_LAW; "NAT_INSTALLED_PLAIN_LAWS",NAT_INSTALLED_PLAIN_LAWS
];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
  Printf.printf "[NAT PLAIN RULE VERIFIED] %s: %s\n%!" name (string_of_thm th)) nat_plain_rule_theorems;;
