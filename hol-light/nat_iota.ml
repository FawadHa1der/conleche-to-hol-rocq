(* The actual stored Nat rule RHSs and their constructed interpretations.
   These equations are constructor-directed; CIRec remains non-delta. *)
open Con_leche;;
open Set_theory_core;;
open Set_theory_omega;;
open Set_model_nat;;
let nat_storedRules = new_definition
 `nat_storedRules = match n_recRaw with CIRec cv major prefix rules -> rules | _ -> []`;;
let nat_zeroRhs = new_definition `nat_zeroRhs = rr_rhs (HD nat_storedRules)`;;
let nat_succRhs = new_definition `nat_succRhs = rr_rhs (HD (TL nat_storedRules))`;;
let NAT_ZERO_RHS = prove
 (`nat_zeroRhs = ELam n_recMotive (ELam (EApp (EBVar 0) (EConst natZeroName [])) (ELam n_recSucc (EBVar 1)))`,
  REWRITE_TAC[nat_zeroRhs; nat_storedRules; n_recRaw; HD; rr_rhs]);;
let NAT_SUCC_RHS = prove
 (`nat_succRhs = ELam n_recMotive (ELam (EApp (EBVar 0) (EConst natZeroName []))
   (ELam n_recSucc (ELam n_natT (EApp (EApp (EBVar 1) (EBVar 0))
     (EApp (EApp (EApp (EApp (EConst natRecName [LParam uParamName]) (EBVar 3)) (EBVar 2)) (EBVar 1)) (EBVar 0))))))`,
  REWRITE_TAC[nat_succRhs; nat_storedRules; n_recRaw; HD; TL; rr_rhs]);;
let NatInterpretation = new_definition
 `NatInterpretation S env cval <=>
    Env_find env natName = SOME n_natRaw /\ Env_find env natZeroName = SOME n_zeroRaw /\
    Env_find env natSuccName = SOME n_succRaw /\ Env_find env natRecName = SOME n_recRaw /\
    (!psi. cval natName psi = st_omega S) /\ (!psi. cval natZeroName psi = st_empty S) /\
    (!psi. cval natSuccName psi = c_natSuccV (st_core S)) /\
    (!psi. cval natRecName psi = c_natRecV (st_core S) (psi uParamName))`;;
let NAT_INSTALLED_INTERPRETATION = prove
 (`!S env cval. NatInterpretation S (n_installedEnv env) (n_recVal S cval)`,
  REWRITE_TAC[NatInterpretation; N_INSTALLED_LOOKUPS; N_INSTALLED_VALUES]);;
let () = Printf.printf "[NAT IOTA] NAT_INTERPRETATION_EXTEND\n%!";;
let NAT_INTERPRETATION_EXTEND = prove
 (`!S env cval ci value. NatInterpretation S env cval /\ Env_find env (ci_name ci) = NONE
    ==> NatInterpretation S (MK_env (CONS ci (env_consts env)) (env_tables env))
      (extend_cval (ci_name ci) value cval)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  SUBGOAL_THEN
    `~(natName = ci_name ci) /\ ~(natZeroName = ci_name ci) /\
     ~(natSuccName = ci_name ci) /\ ~(natRecName = ci_name ci)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ENV_FIND_NONE_NE];
    ASM_SIMP_TAC[extend_cval] THEN REWRITE_TAC[ENV_FIND; env_consts; find_const] THEN
    ASM_REWRITE_TAC[EQ_SYM_EQ; GSYM ENV_FIND]]);;
let NAT_ZERO_INTERP = prove
 (`!S env cval phi rho. NatInterpretation S env cval
    ==> interp S cval env (EConst natZeroName []) phi rho = st_empty S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `natZeroName`; `[]:klevel list`; `n_zeroRaw`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[]);;
let NAT_SUCC_INTERP = prove
 (`!S env cval phi rho. NatInterpretation S env cval
    ==> interp S cval env (EConst natSuccName []) phi rho = c_natSuccV (st_core S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `natSuccName`; `[]:klevel list`; `n_succRaw`] INTERP_ECONST_SOME) THEN ASM_REWRITE_TAC[]);;
let NAT_REC_INTERP = prove
 (`!S env cval phi rho u. NatInterpretation S env cval
    ==> interp S cval env (EConst natRecName [u]) phi rho = c_natRecV (st_core S) (Level_eval phi u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `natRecName`; `[u:klevel]`; `n_recRaw`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[n_recRaw; toConstantVal; cv_lparams; LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let NAT_NATT_INTERP = prove
 (`!S env cval phi rho. NatInterpretation S env cval ==> interp S cval env n_natT phi rho = st_omega S`,
  REWRITE_TAC[NatInterpretation] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC N_NATT_INTERP THEN ASM_REWRITE_TAC[]);;
let NAT_MOTIVE_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> interp S cval env n_recMotive phi rho = c_natMotiveSpace (st_core S) (phi uParamName)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[n_recMotive; interp; NAT_NATT_INTERP; LEVEL_EVAL;
    c_natMotiveSpace; ST_PIV_CORE; st_omega; st_typeU; st_univ]);;
let () = Printf.printf "[NAT IOTA] NAT_STEP_INTERP\n%!";;
let NAT_STEP_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> interp S cval env n_recSucc phi rho = c_natStepSpace (st_core S) (rho 1)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[n_recSucc; interp; NAT_NATT_INTERP; NAT_SUCC_INTERP;
    num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
  REWRITE_TAC[c_natStepSpace] THEN ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_omega; GSYM st_app] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `n:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `ih:V` THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[st_app] THEN MATCH_MP_TAC C_NATSUCCV_APP THEN
  ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_omega]);;
let nat_zeroTower = new_definition
 `nat_zeroTower S u = st_lamV S (c_natMotiveSpace (st_core S) u) (\motive.
    st_lamV S (st_app S motive (st_empty S)) (\z.
      st_lamV S (c_natStepSpace (st_core S) motive) (\s. z)))`;;
let nat_succTower = new_definition
 `nat_succTower S u = st_lamV S (c_natMotiveSpace (st_core S) u) (\motive.
    st_lamV S (st_app S motive (st_empty S)) (\z.
      st_lamV S (c_natStepSpace (st_core S) motive) (\s.
        st_lamV S (st_omega S) (\n. st_app S (st_app S s n)
          (st_app S (st_app S (st_app S (st_app S (c_natRecV (st_core S) u) motive) z) s) n)))))`;;
let () = Printf.printf "[NAT IOTA] NAT_ZERO_RHS_INTERP\n%!";;
let NAT_ZERO_RHS_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> interp S cval env nat_zeroRhs phi rho = nat_zeroTower S (phi uParamName)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NAT_ZERO_RHS; interp; NAT_MOTIVE_INTERP; NAT_STEP_INTERP;
    NAT_ZERO_INTERP; ONE; vpush; nat_zeroTower]);;
let () = Printf.printf "[NAT IOTA] NAT_SUCC_RHS_INTERP\n%!";;
let NAT_SUCC_RHS_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> interp S cval env nat_succRhs phi rho = nat_succTower S (phi uParamName)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NAT_SUCC_RHS; interp; NAT_MOTIVE_INTERP; NAT_STEP_INTERP;
    NAT_ZERO_INTERP; NAT_REC_INTERP; NAT_NATT_INTERP; num_CONV `3`; num_CONV `2`; ONE; vpush;
    LEVEL_EVAL; nat_succTower]);;
let NAT_RHS_WD = prove
 (`!S env cval phi rho. NatInterpretation S env cval
    ==> WellDenoted S cval env nat_zeroRhs phi rho /\ WellDenoted S cval env nat_succRhs phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NatInterpretation] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NAT_ZERO_RHS; NAT_SUCC_RHS; n_recMotive; n_recSucc; n_natT; WellDenoted;
    injectivity "option"; UNWIND_THM1; n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; toConstantVal; cv_lparams; LENGTH]);;
let () = Printf.printf "[NAT IOTA] NAT_ZERO_RULE_EQUATION\n%!";;
let NAT_ZERO_RULE_EQUATION = prove
 (`!S u motive z s. SetTheory S /\ st_mem S motive (c_natMotiveSpace (st_core S) u) /\
    st_mem S z (st_app S motive (st_empty S)) /\ st_mem S s (c_natStepSpace (st_core S) motive)
    ==> st_app S (st_app S (st_app S (st_app S (c_natRecV (st_core S) u) motive) z) s) (st_empty S) =
      st_app S (st_app S (st_app S (nat_zeroTower S u) motive) z) s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[nat_zeroTower; ST_APP_LAMV_ALL] THEN
  ASM_SIMP_TAC[st_app; ST_EMPTY_CORE] THEN MATCH_MP_TAC C_NATRECV_ZERO THEN
  ASM_SIMP_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_app; GSYM ST_EMPTY_CORE]);;
let () = Printf.printf "[NAT IOTA] NAT_SUCC_RULE_EQUATION\n%!";;
let NAT_SUCC_RULE_EQUATION = prove
 (`!S u motive z s n. SetTheory S /\ st_mem S motive (c_natMotiveSpace (st_core S) u) /\
    st_mem S z (st_app S motive (st_empty S)) /\ st_mem S s (c_natStepSpace (st_core S) motive) /\ st_mem S n (st_omega S)
    ==> st_app S (st_app S (st_app S (st_app S (c_natRecV (st_core S) u) motive) z) s)
      (st_app S (c_natSuccV (st_core S)) n) =
      st_app S (st_app S (st_app S (st_app S (nat_succTower S u) motive) z) s) n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[nat_succTower; ST_APP_LAMV_ALL] THEN
  REWRITE_TAC[st_app] THEN MATCH_MP_TAC C_NATRECV_SUCC THEN
  ASM_SIMP_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_omega; GSYM st_app; GSYM ST_EMPTY_CORE]);;
let () = Printf.printf "[NAT IOTA] NAT_ZERO_REDEX_TYPED\n%!";;
let NAT_ZERO_REDEX_TYPED = prove
 (`!S env cval phi rho u motive z s. SetTheory S /\ NatInterpretation S env cval /\
    st_mem S (interp S cval env motive phi rho) (c_natMotiveSpace (st_core S) (Level_eval phi u)) /\
    st_mem S (interp S cval env z phi rho) (st_app S (interp S cval env motive phi rho) (st_empty S)) /\
    st_mem S (interp S cval env s phi rho) (c_natStepSpace (st_core S) (interp S cval env motive phi rho))
    ==> interp S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;EConst natZeroName []]) phi rho =
      interp S cval env (mkAppN (instL [uParamName] [u] nat_zeroRhs) [motive;z;s]) phi rho`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mkAppN; interp; NAT_REC_INTERP; NAT_ZERO_INTERP; INTERP_INSTL;
    NAT_ZERO_RHS_INTERP; LEVEL_SUBSTFN_UPARAM_SINGLE] THEN
  MATCH_MP_TAC NAT_ZERO_RULE_EQUATION THEN ASM_REWRITE_TAC[]);;
let () = Printf.printf "[NAT IOTA] NAT_SUCC_REDEX_TYPED\n%!";;
let NAT_SUCC_REDEX_TYPED = prove
 (`!S env cval phi rho u motive z s n. SetTheory S /\ NatInterpretation S env cval /\
    st_mem S (interp S cval env motive phi rho) (c_natMotiveSpace (st_core S) (Level_eval phi u)) /\
    st_mem S (interp S cval env z phi rho) (st_app S (interp S cval env motive phi rho) (st_empty S)) /\
    st_mem S (interp S cval env s phi rho) (c_natStepSpace (st_core S) (interp S cval env motive phi rho)) /\
    st_mem S (interp S cval env n phi rho) (st_omega S)
    ==> interp S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;EApp (EConst natSuccName []) n]) phi rho =
      interp S cval env (mkAppN (instL [uParamName] [u] nat_succRhs) [motive;z;s;n]) phi rho`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[mkAppN; interp; NAT_REC_INTERP; NAT_SUCC_INTERP; INTERP_INSTL;
    NAT_SUCC_RHS_INTERP; LEVEL_SUBSTFN_UPARAM_SINGLE] THEN
  MATCH_MP_TAC NAT_SUCC_RULE_EQUATION THEN ASM_REWRITE_TAC[]);;
let NAT_ZERO_REDUCT_WD = prove
 (`!S env cval phi rho u motive z s. NatInterpretation S env cval /\
    WellDenoted S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;EConst natZeroName []]) phi rho
    ==> WellDenoted S cval env (mkAppN (instL [uParamName] [u] nat_zeroRhs) [motive;z;s]) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mkAppN; WellDenoted; WELLDENOTED_INSTL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NAT_RHS_WD]);;
let NAT_SUCC_REDUCT_WD = prove
 (`!S env cval phi rho u motive z s n. NatInterpretation S env cval /\
    WellDenoted S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;EApp (EConst natSuccName []) n]) phi rho
    ==> WellDenoted S cval env (mkAppN (instL [uParamName] [u] nat_succRhs) [motive;z;s;n]) phi rho`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mkAppN; WellDenoted; WELLDENOTED_INSTL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NAT_RHS_WD]);;

open Spine_model;;
let () = Printf.printf "[NAT IOTA] NATREC_SPINE_DOMAINS\n%!";;
let NATREC_SPINE_DOMAINS = prove
 (`!S u motive z s n. SetTheory S /\ spine_slots S (c_natRecV (st_core S) u) [motive;z;s;n] /\
    ~(spine_apps S (c_natRecV (st_core S) u) [motive;z;s;n] = st_pt S)
    ==> st_mem S motive (c_natMotiveSpace (st_core S) u) /\
      st_mem S z (st_app S motive (st_empty S)) /\
      st_mem S s (c_natStepSpace (st_core S) motive) /\ st_mem S n (st_omega S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `c_natRecV (st_core S) u`; `motive:V`; `z:V`; `s:V`; `n:V`;
    `c_natMotiveSpace (st_core S) u`; `\m:V. st_app S m (st_empty S)`;
    `\m:V. \z:V. c_natStepSpace (st_core S) m`; `\m:V. \z:V. \s:V. st_omega S`;
    `\m:V. \z:V. \s:V. \n:V. st_app S m n`] SPINE_SLOTS_FOUR)) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ST_PIV_CORE; st_app; ST_EMPTY_CORE; st_omega; st_mem; GSYM c_natRecType] THEN
  MATCH_MP_TAC C_NATRECV_MEM THEN ASM_REWRITE_TAC[GSYM SET_THEORY]);;
let () = Printf.printf "[NAT IOTA] NAT_REDEX_DOMAINS\n%!";;
let NAT_REDEX_DOMAINS = prove
 (`!S env cval phi rho u motive z s major. SetTheory S /\ NatInterpretation S env cval /\
    GradedDenoted S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;major]) phi rho /\
    ~(interp S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;major]) phi rho = st_pt S)
    ==> st_mem S (interp S cval env motive phi rho) (c_natMotiveSpace (st_core S) (Level_eval phi u)) /\
      st_mem S (interp S cval env z phi rho) (st_app S (interp S cval env motive phi rho) (st_empty S)) /\
      st_mem S (interp S cval env s phi rho) (c_natStepSpace (st_core S) (interp S cval env motive phi rho)) /\
      st_mem S (interp S cval env major phi rho) (st_omega S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`[motive:kexpr;z;s;major]`; `S:st_ops`; `cval:kname->(kname->num)->V`;
    `env:kenv`; `phi:kname->num`; `rho:num->V`; `EConst natRecName [u]`] GRADED_SPINE_INV) THEN
  ASM_SIMP_TAC[MAP; NAT_REC_INTERP] THEN STRIP_TAC THEN
  MATCH_MP_TAC NATREC_SPINE_DOMAINS THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(interp S cval env (mkAppN (EConst natRecName [u]) [motive;z;s;major]) phi rho = st_pt S)` THEN
  ASM_SIMP_TAC[SPINE_INTERP_APPS; MAP; NAT_REC_INTERP]);;
let ST_NAT_ISTY = prove
 (`!S. SetTheory S ==> st_IsTy S (st_omega S)`,
  SIMP_TAC[ST_ISTY_CORE; st_omega; C_IS_TY_OMEGA; SET_THEORY]);;
let ST_NAT_ZERO_MEM = prove
 (`!S. SetTheory S ==> st_mem S (st_empty S) (st_omega S)`,
  SIMP_TAC[st_mem; ST_EMPTY_CORE; st_omega; C_EMPTY_MEM_OMEGA; SET_THEORY]);;
let ST_NAT_SUCC_MEM = prove
 (`!S. SetTheory S ==> st_mem S (c_natSuccV (st_core S)) (st_piV S (st_omega S) (\n. st_omega S))`,
  SIMP_TAC[st_mem; ST_PIV_CORE; st_omega; C_NATSUCCV_MEM; SET_THEORY]);;
let ST_NAT_REC_MEM = prove
 (`!S u. SetTheory S ==> st_mem S (c_natRecV (st_core S) u) (c_natRecType (st_core S) u)`,
  SIMP_TAC[st_mem; C_NATRECV_MEM; SET_THEORY]);;
let ST_NAT_MOTIVE_APP = prove
 (`!S u motive n. SetTheory S /\ st_mem S motive (c_natMotiveSpace (st_core S) u) /\ st_mem S n (st_omega S)
    ==> st_IsTy S (st_app S motive n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC (ISPECL [`S:st_ops`; `u:num`; `st_app S motive n`] ST_ISTY_OF_MEM_TYPEU) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[st_mem; st_app; st_typeU; st_univ] THEN
  MATCH_MP_TAC C_NATMOTIVE_APPLY THEN ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_omega]);;
let NAT_CONSTS_GRADED = prove
 (`!S env cval phi rho u. NatInterpretation S env cval ==>
    GradedDenoted S cval env n_natT phi rho /\
    GradedDenoted S cval env (EConst natZeroName []) phi rho /\
    GradedDenoted S cval env (EConst natSuccName []) phi rho /\
    GradedDenoted S cval env (EConst natRecName [u]) phi rho`,
  REWRITE_TAC[NatInterpretation] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[n_natT; GradedDenoted; injectivity "option"; UNWIND_THM1;
    n_natRaw; n_zeroRaw; n_succRaw; n_recRaw; toConstantVal; cv_lparams; LENGTH]);;
let NAT_MOTIVE_GRADED = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> GradedDenoted S cval env n_recMotive phi rho`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[n_recMotive] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_NATT_INTERP; ST_NAT_ISTY; GradedDenoted; interp; ST_ISTY_TYPEU]);;
let NAT_MOTIVE_APP_GRADED = prove
 (`!S env cval phi rho m n u. SetTheory S /\
    GradedDenoted S cval env m phi rho /\ GradedDenoted S cval env n phi rho /\
    st_mem S (interp S cval env m phi rho) (c_natMotiveSpace (st_core S) u) /\
    st_mem S (interp S cval env n phi rho) (st_omega S)
    ==> GradedDenoted S cval env (EApp m n) phi rho /\ st_IsTy S (interp S cval env (EApp m n) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_APP_TYPED THEN MAP_EVERY EXISTS_TAC [`st_omega S`; `\n:V. st_typeU S u`] THEN
    ASM_SIMP_TAC[ST_NAT_ISTY] THEN ASM_SIMP_TAC[ST_PIV_CORE; st_omega; st_typeU; st_univ; GSYM c_natMotiveSpace];
    REWRITE_TAC[interp] THEN MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[]]);;
let NAT_SUCC_APP_GRADED = prove
 (`!S env cval phi rho n. SetTheory S /\ NatInterpretation S env cval /\
    GradedDenoted S cval env n phi rho /\ st_mem S (interp S cval env n phi rho) (st_omega S)
    ==> GradedDenoted S cval env (EApp (EConst natSuccName []) n) phi rho /\
      st_mem S (interp S cval env (EApp (EConst natSuccName []) n) phi rho) (st_omega S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_APP_TYPED THEN MAP_EVERY EXISTS_TAC [`st_omega S`; `\n:V. st_omega S`] THEN
    ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_SUCC_INTERP; ST_NAT_SUCC_MEM; ST_NAT_ISTY];
    ASM_SIMP_TAC[interp; NAT_SUCC_INTERP] THEN
    MATCH_MP_TAC (BETA_RULE(ISPECL [`S:st_ops`; `st_omega S`; `\n:V. st_omega S`;
      `c_natSuccV (st_core S)`; `interp S cval env n phi rho`] ST_APP_MEM_PIV_ALL)) THEN
    ASM_SIMP_TAC[ST_NAT_SUCC_MEM]]);;
let () = Printf.printf "[NAT IOTA] NAT_STEP_GRADED\n%!";;
let NAT_STEP_GRADED = prove
 (`!S env cval phi rho u. SetTheory S /\ NatInterpretation S env cval /\
    st_mem S (rho 1) (c_natMotiveSpace (st_core S) u)
    ==> GradedDenoted S cval env n_recSucc phi rho`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ONE]) THEN REWRITE_TAC[n_recSucc] THEN MATCH_MP_TAC GRADED_FORALL_TYPED THEN
  ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_NATT_INTERP; ST_NAT_ISTY] THEN
  X_GEN_TAC `n:V` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC GRADED_FORALL_TYPED THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
        `vpush n (rho:num->V)`; `EBVar 2`; `EBVar 0`; `u:num`] NAT_MOTIVE_APP_GRADED) THEN
      ASM_SIMP_TAC[CONJUNCT1 GradedDenoted; interp; num_CONV `2`; ONE; vpush] THEN MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[interp; num_CONV `2`; ONE; vpush] THEN
      MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `ih:V` THEN DISCH_TAC THEN MATCH_MP_TAC NAT_MOTIVE_APP_GRADED THEN EXISTS_TAC `u:num` THEN
      ASM_SIMP_TAC[GradedDenoted; interp; num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
      MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
        `vpush ih (vpush n (rho:num->V))`; `EBVar 1`] NAT_SUCC_APP_GRADED) THEN
      ASM_SIMP_TAC[GradedDenoted; interp; ONE; vpush]];
    REWRITE_TAC[interp] THEN ASM_SIMP_TAC[ST_ISTY_PIV]]);;
let nat_zeroTowerType = new_definition
 `nat_zeroTowerType S u = st_piV S (c_natMotiveSpace (st_core S) u) (\motive.
    st_piV S (st_app S motive (st_empty S)) (\z.
      st_piV S (c_natStepSpace (st_core S) motive) (\s. st_app S motive (st_empty S))))`;;
let nat_succTowerType = new_definition
 `nat_succTowerType S u = st_piV S (c_natMotiveSpace (st_core S) u) (\motive.
    st_piV S (st_app S motive (st_empty S)) (\z.
      st_piV S (c_natStepSpace (st_core S) motive) (\s.
        st_piV S (st_omega S) (\n. st_app S motive (c_vsucc (st_core S) n)))))`;;
let ST_NAT_SPACES_ISTY = prove
 (`!S u m. SetTheory S ==> st_IsTy S (c_natMotiveSpace (st_core S) u) /\ st_IsTy S (c_natStepSpace (st_core S) m)`,
  SIMP_TAC[c_natMotiveSpace; c_natStepSpace; ST_ISTY_CORE; C_IS_TY_PIV; SET_THEORY]);;
let NAT_ZERO_BINDER_INTERP = prove
 (`!S env cval phi rho m. NatInterpretation S env cval ==>
    interp S cval env (EApp (EBVar 0) (EConst natZeroName [])) phi (vpush m rho) = st_app S m (st_empty S)`,
  SIMP_TAC[interp; NAT_ZERO_INTERP; vpush]);;
let nat_use th rews = ASSUM_LIST(fun hs -> STRIP_ASSUME_TAC(SIMP_RULE (hs @ rews) th));;
let () = Printf.printf "[NAT IOTA] NAT_ZERO_RHS_GRADED_TYPED\n%!";;
let NAT_ZERO_RHS_GRADED_TYPED = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> GradedDenoted S cval env nat_zeroRhs phi rho /\
      st_mem S (interp S cval env nat_zeroRhs phi rho) (nat_zeroTowerType S (phi uParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NAT_ZERO_RHS; nat_zeroTowerType] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[NAT_MOTIVE_GRADED; NAT_MOTIVE_INTERP; ST_NAT_SPACES_ISTY] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush m (rho:num->V)`; `EBVar 0`; `EConst natZeroName []`; `(phi:kname->num) uParamName`] NAT_MOTIVE_APP_GRADED)
    [NAT_CONSTS_GRADED; NAT_ZERO_INTERP; ST_NAT_ZERO_MEM; CONJUNCT1 GradedDenoted; interp; vpush] THEN MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[NAT_ZERO_BINDER_INTERP; vpush; ST_ISTY_PIV] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush z (vpush m (rho:num->V))`; `(phi:kname->num) uParamName`] NAT_STEP_GRADED) THEN
  ASM_SIMP_TAC[ONE; vpush] THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[NAT_STEP_INTERP; ST_NAT_SPACES_ISTY; GradedDenoted; interp; ONE; vpush]);;
let () = Printf.printf "[NAT IOTA] NAT_REC_APPS_GRADED\n%!";;
let NAT_REC_APPS_GRADED = prove
 (`!S env cval phi rho u m z s n. SetTheory S /\ NatInterpretation S env cval /\
    GradedDenoted S cval env m phi rho /\ GradedDenoted S cval env z phi rho /\
    GradedDenoted S cval env s phi rho /\ GradedDenoted S cval env n phi rho /\
    st_mem S (interp S cval env m phi rho) (c_natMotiveSpace (st_core S) (Level_eval phi u)) /\
    st_mem S (interp S cval env z phi rho) (st_app S (interp S cval env m phi rho) (st_empty S)) /\
    st_mem S (interp S cval env s phi rho) (c_natStepSpace (st_core S) (interp S cval env m phi rho)) /\
    st_mem S (interp S cval env n phi rho) (st_omega S)
    ==> GradedDenoted S cval env (mkAppN (EConst natRecName [u]) [m;z;s;n]) phi rho /\
      st_mem S (interp S cval env (mkAppN (EConst natRecName [u]) [m;z;s;n]) phi rho)
        (st_app S (interp S cval env m phi rho) (interp S cval env n phi rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `EConst natRecName [u]`; `m:kexpr`; `c_natMotiveSpace (st_core S) (Level_eval phi u)`;
    `\m:V. st_piV S (st_app S m (st_empty S)) (\z:V. st_piV S (c_natStepSpace (st_core S) m)
      (\s:V. st_piV S (st_omega S) (\n:V. st_app S m n)))`] GRADED_APP_MEM)) THEN
  ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_REC_INTERP; ST_NAT_SPACES_ISTY] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ST_PIV_CORE; st_app; ST_EMPTY_CORE; st_omega; GSYM c_natRecType; ST_NAT_REC_MEM]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `EApp (EConst natRecName [u]) m`; `z:kexpr`; `st_app S (interp S cval env m phi rho) (st_empty S)`;
    `\z:V. st_piV S (c_natStepSpace (st_core S) (interp S cval env m phi rho))
      (\s:V. st_piV S (st_omega S) (\n:V. st_app S (interp S cval env m phi rho) n))`] GRADED_APP_MEM)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `Level_eval phi u` THEN ASM_SIMP_TAC[ST_NAT_ZERO_MEM]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `EApp (EApp (EConst natRecName [u]) m) z`; `s:kexpr`; `c_natStepSpace (st_core S) (interp S cval env m phi rho)`;
    `\s:V. st_piV S (st_omega S) (\n:V. st_app S (interp S cval env m phi rho) n)`] GRADED_APP_MEM)) THEN
  ASM_SIMP_TAC[ST_NAT_SPACES_ISTY] THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `EApp (EApp (EApp (EConst natRecName [u]) m) z) s`; `n:kexpr`; `st_omega S`;
    `\n:V. st_app S (interp S cval env m phi rho) n`] GRADED_APP_MEM)) THEN
  ASM_SIMP_TAC[ST_NAT_ISTY; mkAppN]);;
let () = Printf.printf "[NAT IOTA] NAT_STEP_APP_GRADED\n%!";;
let NAT_STEP_APP_GRADED = prove
 (`!S env cval phi rho u motive s n ih. SetTheory S /\
    GradedDenoted S cval env s phi rho /\ GradedDenoted S cval env n phi rho /\ GradedDenoted S cval env ih phi rho /\
    st_mem S motive (c_natMotiveSpace (st_core S) u) /\
    st_mem S (interp S cval env s phi rho) (c_natStepSpace (st_core S) motive) /\
    st_mem S (interp S cval env n phi rho) (st_omega S) /\
    st_mem S (interp S cval env ih phi rho) (st_app S motive (interp S cval env n phi rho))
    ==> GradedDenoted S cval env (EApp (EApp s n) ih) phi rho /\
      st_mem S (interp S cval env (EApp (EApp s n) ih) phi rho)
        (st_app S motive (c_vsucc (st_core S) (interp S cval env n phi rho)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `s:kexpr`; `n:kexpr`; `st_omega S`;
    `\n:V. st_piV S (st_app S motive n) (\ih:V. st_app S motive (c_vsucc (st_core S) n))`] GRADED_APP_MEM)) THEN
  ASM_SIMP_TAC[ST_NAT_ISTY] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[ST_PIV_CORE; st_app; st_omega; GSYM c_natStepSpace]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `EApp s n`; `ih:kexpr`; `st_app S motive (interp S cval env n phi rho)`;
    `\ih:V. st_app S motive (c_vsucc (st_core S) (interp S cval env n phi rho))`] GRADED_APP_MEM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_REWRITE_TAC[]);;
let ST_NAT_VSUCC_MEM = prove
 (`!S n. SetTheory S /\ st_mem S n (st_omega S) ==> st_mem S (c_vsucc (st_core S) n) (st_omega S)`,
  SIMP_TAC[st_mem; st_omega; C_VSUCC_MEM_OMEGA; SET_THEORY]);;
let () = Printf.printf "[NAT IOTA] NAT_SUCC_RHS_GRADED_TYPED\n%!";;
let NAT_SUCC_RHS_GRADED_TYPED = prove
 (`!S env cval phi rho. SetTheory S /\ NatInterpretation S env cval
    ==> GradedDenoted S cval env nat_succRhs phi rho /\
      st_mem S (interp S cval env nat_succRhs phi rho) (nat_succTowerType S (phi uParamName))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NAT_SUCC_RHS; nat_succTowerType] THEN
  MATCH_MP_TAC GRADED_LAM_MEM_AS THEN ASM_SIMP_TAC[NAT_MOTIVE_GRADED; NAT_MOTIVE_INTERP; ST_NAT_SPACES_ISTY] THEN
  X_GEN_TAC `m:V` THEN DISCH_TAC THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush m (rho:num->V)`; `EBVar 0`; `EConst natZeroName []`; `(phi:kname->num) uParamName`] NAT_MOTIVE_APP_GRADED)
    [NAT_CONSTS_GRADED; NAT_ZERO_INTERP; ST_NAT_ZERO_MEM; CONJUNCT1 GradedDenoted; interp; vpush] THEN MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[NAT_ZERO_BINDER_INTERP; vpush; ST_ISTY_PIV] THEN
  X_GEN_TAC `z:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush z (vpush m (rho:num->V))`; `(phi:kname->num) uParamName`] NAT_STEP_GRADED) THEN
  ASM_SIMP_TAC[ONE; vpush] THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[NAT_STEP_INTERP; ST_NAT_SPACES_ISTY; ONE; vpush; ST_ISTY_PIV] THEN
  X_GEN_TAC `s:V` THEN DISCH_TAC THEN MATCH_MP_TAC GRADED_LAM_MEM_AS THEN
  ASM_SIMP_TAC[NAT_CONSTS_GRADED; NAT_NATT_INTERP; ST_NAT_ISTY] THEN
  X_GEN_TAC `n:V` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush n (vpush s (vpush z (vpush m (rho:num->V))))`; `LParam uParamName`;
    `EBVar 3`; `EBVar 2`; `EBVar 1`; `EBVar 0`] NAT_REC_APPS_GRADED) THEN
  ASM_SIMP_TAC[CONJUNCT1 GradedDenoted; interp; num_CONV `3`; num_CONV `2`; ONE; vpush; LEVEL_EVAL; mkAppN] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `vpush n (vpush s (vpush z (vpush m (rho:num->V))))`; `(phi:kname->num) uParamName`; `m:V`;
    `EBVar 1`; `EBVar 0`; `mkAppN (EConst natRecName [LParam uParamName]) [EBVar 3;EBVar 2;EBVar 1;EBVar 0]`] NAT_STEP_APP_GRADED) THEN
  ASM_SIMP_TAC[CONJUNCT1 GradedDenoted; interp; num_CONV `3`; num_CONV `2`; ONE; vpush; LEVEL_EVAL; mkAppN] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN
  EXISTS_TAC `(phi:kname->num) uParamName` THEN ASM_SIMP_TAC[ST_NAT_VSUCC_MEM]);;
let NAT_ZERO_TOWER_MEM = prove
 (`!S u. SetTheory S ==> st_mem S (nat_zeroTower S u) (nat_zeroTowerType S u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[nat_zeroTower; nat_zeroTowerType] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `m:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `z:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_SIMP_TAC[ST_NAT_ZERO_MEM]);;
let NAT_SUCC_TOWER_MEM = prove
 (`!S u. SetTheory S ==> st_mem S (nat_succTower S u) (nat_succTowerType S u)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `n_installedEnv Env_empty`; `n_recVal S (\n:kname. \psi:kname->num. st_pt S)`;
    `\n:kname. u:num`; `\i:num. st_pt S`] NAT_SUCC_RHS_GRADED_TYPED) THEN
  ASM_SIMP_TAC[NAT_INSTALLED_INTERPRETATION; NAT_SUCC_RHS_INTERP] THEN MESON_TAC[]);;
let NAT_ZERO_TOWER_SLOTS = prove
 (`!S u m z s. SetTheory S /\ st_mem S m (c_natMotiveSpace (st_core S) u) /\
    st_mem S z (st_app S m (st_empty S)) /\ st_mem S s (c_natStepSpace (st_core S) m)
    ==> spine_slots S (nat_zeroTower S u) [m;z;s]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `nat_zeroTower S u`; `m:V`; `z:V`; `s:V`;
    `c_natMotiveSpace (st_core S) u`; `\m:V. st_app S m (st_empty S)`;
    `\m:V. \z:V. c_natStepSpace (st_core S) m`; `\m:V. \z:V. \s:V. st_app S m (st_empty S)`] SPINE_SLOTS_THREE_TYPED)) THEN
  ASM_SIMP_TAC[GSYM nat_zeroTowerType; NAT_ZERO_TOWER_MEM; ST_NAT_SPACES_ISTY] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_SIMP_TAC[ST_NAT_ZERO_MEM]; SIMP_TAC[]]);;
let NAT_SUCC_TOWER_SLOTS = prove
 (`!S u m z s n. SetTheory S /\ st_mem S m (c_natMotiveSpace (st_core S) u) /\
    st_mem S z (st_app S m (st_empty S)) /\ st_mem S s (c_natStepSpace (st_core S) m) /\ st_mem S n (st_omega S)
    ==> spine_slots S (nat_succTower S u) [m;z;s;n]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`S:st_ops`; `nat_succTower S u`; `m:V`; `z:V`; `s:V`; `n:V`;
    `c_natMotiveSpace (st_core S) u`; `\m:V. st_app S m (st_empty S)`;
    `\m:V. \z:V. c_natStepSpace (st_core S) m`; `\m:V. \z:V. \s:V. st_omega S`;
    `\m:V. \z:V. \s:V. \n:V. st_app S m (c_vsucc (st_core S) n)`] SPINE_SLOTS_FOUR_TYPED)) THEN
  ASM_SIMP_TAC[GSYM nat_succTowerType; NAT_SUCC_TOWER_MEM; ST_NAT_SPACES_ISTY; ST_NAT_ISTY] THEN ANTS_TAC THENL
   [MATCH_MP_TAC ST_NAT_MOTIVE_APP THEN EXISTS_TAC `u:num` THEN ASM_SIMP_TAC[ST_NAT_ZERO_MEM]; SIMP_TAC[]]);;
let NAT_SUCC_ARG_DOMAIN = prove
 (`!S env cval phi rho n. SetTheory S /\ NatInterpretation S env cval /\
    GradedDenoted S cval env (EApp (EConst natSuccName []) n) phi rho /\
    st_mem S (interp S cval env (EApp (EConst natSuccName []) n) phi rho) (st_omega S)
    ==> st_mem S (interp S cval env n phi rho) (st_omega S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(interp S cval env (EApp (EConst natSuccName []) n) phi rho = st_pt S)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `st_core S` C_PT_NOT_MEM_OMEGA) THEN
    ASM_REWRITE_TAC[GSYM SET_THEORY; GSYM st_mem; GSYM st_pt; GSYM st_omega] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `GradedDenoted S cval env (EApp (EConst natSuccName []) n) phi rho` THEN
  REWRITE_TAC[GradedDenoted] THEN STRIP_TAC THEN
  MATCH_MP_TAC SPINE_SLOT_DOMAIN THEN MAP_EVERY EXISTS_TAC
    [`interp S cval env (EConst natSuccName []) phi rho`; `\n:V. st_omega S`] THEN
  ASM_SIMP_TAC[NAT_SUCC_INTERP; ST_NAT_SUCC_MEM] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(interp S cval env (EApp (EConst natSuccName []) n) phi rho = st_pt S)` THEN
    ASM_SIMP_TAC[interp; NAT_SUCC_INTERP] THEN MESON_TAC[SPINE_APP_PT];
    MAP_EVERY EXISTS_TAC [`p:bool`; `A:V`; `B:V->V`] THEN ASM_MESON_TAC[NAT_SUCC_INTERP]]);;
let () = Printf.printf "[NAT IOTA] NAT_ZERO_GRED_SOUND\n%!";;
let NAT_ZERO_GRED_SOUND = prove
 (`!S env cval Gamma u m z s. SetTheory S /\ NatInterpretation S env cval ==>
    GRedSem S cval env Gamma (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])
      (mkAppN (instL [uParamName] [u] nat_zeroRhs) [m;z;s])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `rho:num->V`; `u:klevel`; `m:kexpr`; `z:kexpr`; `s:kexpr`; `EConst natZeroName []`] NAT_REDEX_DOMAINS) [] THEN
  CONJ_TAC THENL
   [nat_use (ISPECL [`[m:kexpr;z;s;EConst natZeroName []]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
      `phi:kname->num`; `rho:num->V`; `EConst natRecName [u]`] GRADED_SPINE_INV) [ALL] THEN
    nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
      `Level_substFn phi [uParamName] [u]`; `rho:num->V`] NAT_ZERO_RHS_GRADED_TYPED) [] THEN
    MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
    ASM_SIMP_TAC[ALL; MAP; GRADED_INSTL; INTERP_INSTL; NAT_ZERO_RHS_INTERP; LEVEL_SUBSTFN_UPARAM_SINGLE] THEN
    MATCH_MP_TAC NAT_ZERO_TOWER_SLOTS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NAT_ZERO_REDEX_TYPED THEN ASM_REWRITE_TAC[]]);;
let () = Printf.printf "[NAT IOTA] NAT_SUCC_GRED_SOUND\n%!";;
let NAT_SUCC_GRED_SOUND = prove
 (`!S env cval Gamma u m z s n. SetTheory S /\ NatInterpretation S env cval ==>
    GRedSem S cval env Gamma (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])
      (mkAppN (instL [uParamName] [u] nat_succRhs) [m;z;s;n])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GRedSem] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `rho:num->V`; `u:klevel`; `m:kexpr`; `z:kexpr`; `s:kexpr`; `EApp (EConst natSuccName []) n`] NAT_REDEX_DOMAINS) [] THEN
  nat_use (ISPECL [`[m:kexpr;z;s;EApp (EConst natSuccName []) n]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
    `phi:kname->num`; `rho:num->V`; `EConst natRecName [u]`] GRADED_SPINE_INV) [ALL] THEN
  nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`; `phi:kname->num`;
    `rho:num->V`; `n:kexpr`] NAT_SUCC_ARG_DOMAIN) [] THEN
  SUBGOAL_THEN `GradedDenoted S cval env n phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[GradedDenoted]; ALL_TAC] THEN
  CONJ_TAC THENL
   [nat_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
      `Level_substFn phi [uParamName] [u]`; `rho:num->V`] NAT_SUCC_RHS_GRADED_TYPED) [] THEN
    MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
    ASM_SIMP_TAC[ALL; MAP; GRADED_INSTL; INTERP_INSTL; NAT_SUCC_RHS_INTERP; LEVEL_SUBSTFN_UPARAM_SINGLE] THEN
    MATCH_MP_TAC NAT_SUCC_TOWER_SLOTS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NAT_SUCC_REDEX_TYPED THEN ASM_REWRITE_TAC[]]);;
let NAT_INSTALLED_GRED_SOUND = prove
 (`!S env cval Gamma u m z s n. SetTheory S ==>
    GRedSem S (n_recVal S cval) (n_installedEnv env) Gamma
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])
      (mkAppN (instL [uParamName] [u] nat_zeroRhs) [m;z;s]) /\
    GRedSem S (n_recVal S cval) (n_installedEnv env) Gamma
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])
      (mkAppN (instL [uParamName] [u] nat_succRhs) [m;z;s;n])`,
  SIMP_TAC[NAT_ZERO_GRED_SOUND; NAT_SUCC_GRED_SOUND; NAT_INSTALLED_INTERPRETATION]);;
let NAT_GRED_FRESH_EXTENSION = prove
 (`!S env cval ci value Gamma u m z s n. SetTheory S /\ NatInterpretation S env cval /\
    Env_find env (ci_name ci) = NONE ==>
    GRedSem S (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env)) Gamma
      (mkAppN (EConst natRecName [u]) [m;z;s;EConst natZeroName []])
      (mkAppN (instL [uParamName] [u] nat_zeroRhs) [m;z;s]) /\
    GRedSem S (extend_cval (ci_name ci) value cval) (MK_env (CONS ci (env_consts env)) (env_tables env)) Gamma
      (mkAppN (EConst natRecName [u]) [m;z;s;EApp (EConst natSuccName []) n])
      (mkAppN (instL [uParamName] [u] nat_succRhs) [m;z;s;n])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `NatInterpretation S (MK_env (CONS ci (env_consts env)) (env_tables env))
    (extend_cval (ci_name ci) value cval)` ASSUME_TAC THENL
   [MATCH_MP_TAC NAT_INTERPRETATION_EXTEND THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[NAT_ZERO_GRED_SOUND; NAT_SUCC_GRED_SOUND]]);;
let nat_iota_theorems = [
  "NAT_ZERO_RHS",NAT_ZERO_RHS; "NAT_SUCC_RHS",NAT_SUCC_RHS;
  "NAT_INSTALLED_INTERPRETATION",NAT_INSTALLED_INTERPRETATION;
  "NAT_INTERPRETATION_EXTEND",NAT_INTERPRETATION_EXTEND;
  "NAT_ZERO_RHS_INTERP",NAT_ZERO_RHS_INTERP; "NAT_SUCC_RHS_INTERP",NAT_SUCC_RHS_INTERP;
  "NAT_ZERO_REDEX_TYPED",NAT_ZERO_REDEX_TYPED; "NAT_SUCC_REDEX_TYPED",NAT_SUCC_REDEX_TYPED;
  "NATREC_SPINE_DOMAINS",NATREC_SPINE_DOMAINS; "NAT_REDEX_DOMAINS",NAT_REDEX_DOMAINS;
  "NAT_ZERO_RHS_GRADED_TYPED",NAT_ZERO_RHS_GRADED_TYPED; "NAT_SUCC_RHS_GRADED_TYPED",NAT_SUCC_RHS_GRADED_TYPED;
  "NAT_ZERO_TOWER_SLOTS",NAT_ZERO_TOWER_SLOTS; "NAT_SUCC_TOWER_SLOTS",NAT_SUCC_TOWER_SLOTS;
  "NAT_SUCC_ARG_DOMAIN",NAT_SUCC_ARG_DOMAIN;
  "NAT_ZERO_GRED_SOUND",NAT_ZERO_GRED_SOUND; "NAT_SUCC_GRED_SOUND",NAT_SUCC_GRED_SOUND;
  "NAT_INSTALLED_GRED_SOUND",NAT_INSTALLED_GRED_SOUND; "NAT_GRED_FRESH_EXTENSION",NAT_GRED_FRESH_EXTENSION
];;
let () =
  List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
    Printf.printf "[NAT IOTA VERIFIED] %s: %s\n%!" name (string_of_thm th)) nat_iota_theorems;
  let expected = [ETA_AX; SELECT_AX; INFINITY_AX] in
  if List.length (axioms ()) <> List.length expected || not (List.for_all (fun ax ->
    List.exists (fun trusted -> aconv (concl ax) (concl trusted)) expected) (axioms ()))
  then failwith "Unexpected HOL axiom set after Nat iota";
  Printf.printf "[NAT IOTA AUDIT] %d closed theorems; exactly ETA_AX, SELECT_AX, INFINITY_AX.\n%!" (List.length nat_iota_theorems);;
