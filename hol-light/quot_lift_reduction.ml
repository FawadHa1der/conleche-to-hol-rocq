(* Graded reduction for the actual Quot.lift rule. The only disjunctive
   hypothesis is supplied by the source's strict/case-3 firing distinction. *)
open Con_leche;;
open Set_model_quot;;
open Spine_model;;
open Source_quot_execution;;
open Source_quot_reduction;;
open Quot_rule_values;;
open Quot_spine_values;;
open Quot_rule_graded;;
let QUOT_LEVEL_SUBST_UV = prove
 (`!phi u v. Level_substFn phi [uParamName;vParamName] [u;v] uParamName = Level_eval phi u /\
    Level_substFn phi [uParamName;vParamName] [u;v] vParamName = Level_eval phi v`,
  REWRITE_TAC[LEVEL_SUBSTFN; LEVEL_SUBST_GO; LEVEL_SUBST_HEAD; uParamName; vParamName;
    injectivity "kname"; injectivity "list"; ARITH_EQ]);;
let QUOT_LIFT_HEAD_INTERP = prove
 (`!S env cval phi rho u v. QuotInterpretation S env cval ==>
    interp S cval env (EConst quotLiftName [u;v]) phi rho = c_quotLiftV (st_core S) (Level_eval phi u) (Level_eval phi v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `quotLiftName`; `[u:klevel;v]`; `q_liftRaw`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[q_liftRaw; toConstantVal; cv_lparams; QUOT_LEVEL_SUBST_UV]);;
let QUOT_MK_HEAD_INTERP = prove
 (`!S env cval phi rho u. QuotInterpretation S env cval ==>
    interp S cval env (EConst quotMkName [u]) phi rho = c_quotMkV (st_core S) (Level_eval phi u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[QUOT_INTERPRETATION] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`;
    `quotMkName`; `[u:klevel]`; `q_mkRaw`] INTERP_ECONST_SOME) THEN
  ASM_REWRITE_TAC[q_mkRaw; toConstantVal; cv_lparams; LEVEL_SUBSTFN_UPARAM_SINGLE]);;
let QUOT_LIFT_REDUCT_GRADED_VALUE = prove
 (`!S env cval phi rho u v u' A R D f h A' R' a.
    SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\ QuotInterpretation S env cval /\
    GradedDenoted S cval env (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) phi rho /\
    ~(interp S cval env (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) phi rho = st_pt S) /\
    (~(Level_eval phi u = 0) \/ (Level_eval phi u' = Level_eval phi u /\
      st_mem S (interp S cval env A' phi rho) (st_typeU S (Level_eval phi u')) /\
      st_mem S (interp S cval env R' phi rho) (c_relSpace (st_core S) (interp S cval env A' phi rho)) /\
      st_mem S (interp S cval env a phi rho) (interp S cval env A' phi rho))) ==>
    GradedDenoted S cval env (mkAppN (instL [uParamName;vParamName] [u;v] source_quotLiftRhs) [A;R;D;f;h;a]) phi rho /\
    interp S cval env (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) phi rho =
    interp S cval env (mkAppN (instL [uParamName;vParamName] [u;v] source_quotLiftRhs) [A;R;D;f;h;a]) phi rho`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  quot_use (ISPECL [`[A:kexpr;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]`; `S:st_ops`;
    `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `rho:num->V`; `EConst quotLiftName [u;v]`] GRADED_SPINE_INV)
    [ALL; MAP; QUOT_LIFT_HEAD_INTERP; QUOT_MK_HEAD_INTERP; SPINE_INTERP_APPS] THEN
  quot_use (ISPECL [`[A':kexpr;R';a]`; `S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`;
    `phi:kname->num`; `rho:num->V`; `EConst quotMkName [u']`] GRADED_SPINE_INV) [ALL; MAP; QUOT_MK_HEAD_INTERP] THEN
  SUBGOAL_THEN
    `~(spine_apps S (c_quotLiftV (st_core S) (Level_eval phi u) (Level_eval phi v))
      [interp S cval env A phi rho;interp S cval env R phi rho;interp S cval env D phi rho;interp S cval env f phi rho;
       interp S cval env h phi rho;spine_apps S (c_quotMkV (st_core S) (Level_eval phi u'))
         [interp S cval env A' phi rho;interp S cval env R' phi rho;interp S cval env a phi rho]] = st_pt S)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(interp S cval env (mkAppN (EConst quotLiftName [u;v])
      [A;R;D;f;h;mkAppN (EConst quotMkName [u']) [A';R';a]]) phi rho = st_pt S)` THEN
    ASM_SIMP_TAC[SPINE_INTERP_APPS; QUOT_LIFT_HEAD_INTERP; QUOT_MK_HEAD_INTERP; MAP]; ALL_TAC] THEN
  quot_use (ISPECL [`S:st_ops`; `Level_eval phi u`; `Level_eval phi v`; `Level_eval phi u'`;
    `interp S cval env A phi rho`; `interp S cval env R phi rho`; `interp S cval env D phi rho`;
    `interp S cval env f phi rho`; `interp S cval env h phi rho`;
    `interp S cval env A' phi rho`; `interp S cval env R' phi rho`; `interp S cval env a phi rho`] QUOT_LIFT_SPINE_EQUATION)
    [LET_DEF; LET_END_DEF] THEN
  quot_use (ISPECL [`S:st_ops`; `Level_eval phi u`; `Level_eval phi v`;
    `interp S cval env A phi rho`; `interp S cval env R phi rho`; `interp S cval env D phi rho`;
    `interp S cval env f phi rho`; `interp S cval env h phi rho`;
    `spine_apps S (c_quotMkV (st_core S) (Level_eval phi u')) [interp S cval env A' phi rho;interp S cval env R' phi rho;interp S cval env a phi rho]`]
    QUOT_LIFT_SPINE_DOMAINS) [] THEN
  CONJ_TAC THENL
   [quot_use (ISPECL [`S:st_ops`; `env:kenv`; `cval:kname->(kname->num)->V`;
      `Level_substFn phi [uParamName;vParamName] [u;v]`; `rho:num->V`] QUOT_LIFT_RHS_GRADED_TYPED) [] THEN
    MATCH_MP_TAC GRADED_SPINE_OF_SLOTS THEN
    ASM_SIMP_TAC[ALL; MAP; GRADED_INSTL; INTERP_INSTL; QUOT_LIFT_RHS_INTERP; QUOT_LEVEL_SUBST_UV] THEN
    MATCH_MP_TAC QUOT_LIFT_TOWER_SLOTS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SPINE_INTERP_APPS; MAP; INTERP_INSTL; QUOT_LIFT_RHS_INTERP; QUOT_LEVEL_SUBST_UV;
      QUOT_LIFT_HEAD_INTERP; QUOT_MK_HEAD_INTERP]]);;
let quot_lift_reduction_theorems = [
 "QUOT_LEVEL_SUBST_UV",QUOT_LEVEL_SUBST_UV;
 "QUOT_LIFT_HEAD_INTERP",QUOT_LIFT_HEAD_INTERP;
 "QUOT_MK_HEAD_INTERP",QUOT_MK_HEAD_INTERP;
 "QUOT_LIFT_REDUCT_GRADED_VALUE",QUOT_LIFT_REDUCT_GRADED_VALUE];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[QUOT LIFT REDUCTION VERIFIED] %s\n%!" name) quot_lift_reduction_theorems;;
