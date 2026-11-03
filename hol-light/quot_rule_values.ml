(* Typed value of the actual Quot.lift RHS. The original invariant-proof
   binder is retained and interpreted through the installed Eq law. *)
open Con_leche;;
open Set_model_quot;;
open Source_quot_execution;;
open Spine_model;;
let QUOT_LIFT_TOWER = new_definition
 `quot_liftTower S u v = st_lamV S (st_typeU S u) (\a. st_lamV S (c_relSpace (st_core S) a) (\r.
    st_lamV S (st_typeU S v) (\d. st_lamV S (st_piV S a (\x. d)) (\f.
      st_lamV S (c_quotInvSpace (st_core S) a r f) (\h. st_lamV S a (\x. st_app S f x))))))`;;
let QUOT_LIFT_TOWER_TYPE = new_definition
 `quot_liftTowerType S u v = st_piV S (st_typeU S u) (\a. st_piV S (c_relSpace (st_core S) a) (\r.
    st_piV S (st_typeU S v) (\d. st_piV S (st_piV S a (\x. d)) (\f.
      st_piV S (c_quotInvSpace (st_core S) a r f) (\h. st_piV S a (\x. d))))))`;;
let QUOT_LIFT_TOWER_MEM = prove
 (`!S u v. SetTheory S ==> st_mem S (quot_liftTower S u v) (quot_liftTowerType S u v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[QUOT_LIFT_TOWER; QUOT_LIFT_TOWER_TYPE] THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `d:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `f:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_SIMP_TAC[ST_ISTY_PIV] THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN
  MATCH_MP_TAC ST_LAMV_MEM THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[Q_FUN_APP; ST_ISTY_OF_MEM_TYPEU]);;
let QUOT_LIFT_TOWER_APP = prove
 (`!S u v a r d f h x. SetTheory S /\ st_mem S a (st_typeU S u) /\ st_mem S r (c_relSpace (st_core S) a) /\
    st_mem S d (st_typeU S v) /\ st_mem S f (st_piV S a (\x. d)) /\ st_mem S h (c_quotInvSpace (st_core S) a r f) /\ st_mem S x a ==>
    spine_apps S (quot_liftTower S u v) [a;r;d;f;h;x] = st_app S f x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QUOT_LIFT_TOWER; spine_apps; ST_APP_LAMV_ALL]);;
let QUOT_LIFT_INV_INTERP = prove
 (`!S env cval phi rho a r d f. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI /\
    st_mem S d (st_typeU S (phi vParamName)) /\ st_mem S f (st_piV S a (\x. d)) ==>
    interp S cval env q_liftH phi (vpush f (vpush d (vpush r (vpush a rho)))) = c_quotInvSpace (st_core S) a r f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[q_liftH; q_ap2; q_ap3; interp; Q_EQCONST_INTERP; q_v; LEVEL_EVAL;
    num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush] THEN
  REWRITE_TAC[c_quotInvSpace] THEN ASM_SIMP_TAC[GSYM ST_PIV_CORE; GSYM st_app] THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `x:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `y:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_PIV_CONGR THEN X_GEN_TAC `h:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC Q_EQ_APP THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[LEVEL_EVAL] THEN ASM_MESON_TAC[Q_FUN_APP]);;
let QUOT_LIFT_RHS_INTERP = prove
 (`!S env cval phi rho. SetTheory S /\ EnvModel_pred S env cval /\ Env_find env eqName = SOME eqCI ==>
    interp S cval env source_quotLiftRhs phi rho = quot_liftTower S (phi uParamName) (phi vParamName)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_QUOT_LIFT_RHS; SOURCE_QUOT_LIFT_RULE; q_liftRaw; HD; rr_rhs; q_liftF; q_rel;
    interp; q_u; q_v; LEVEL_EVAL; num_CONV `4`; num_CONV `3`; num_CONV `2`; ONE; vpush; QUOT_LIFT_TOWER] THEN
  ASM_SIMP_TAC[Q_REL_CORE] THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `a:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `r:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `d:V` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ST_LAMV_CONGR THEN X_GEN_TAC `f:V` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[QUOT_LIFT_INV_INTERP]);;
let QUOT_MK_FIT_DOMAINS = prove
 (`!S env cval phi rho a r x rest. SetTheory S /\ teleFit S cval env phi rho q_mkType [a;r;x] rest ==>
    st_mem S a (st_typeU S (phi uParamName)) /\ st_mem S r (c_relSpace (st_core S) a) /\ st_mem S x a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC `teleFit S cval env phi rho q_mkType [a;r;x] rest` THEN
  ASM_SIMP_TAC[q_mkType; Source_telescope.SOURCE_TELEFIT_PI_EQ; q_rel; interp; q_u; LEVEL_EVAL;
    ONE; vpush; Q_REL_CORE] THEN MESON_TAC[]);;
let quot_rule_values_theorems = [
 "QUOT_LIFT_TOWER_MEM",QUOT_LIFT_TOWER_MEM;
 "QUOT_LIFT_TOWER_APP",QUOT_LIFT_TOWER_APP;
 "QUOT_LIFT_INV_INTERP",QUOT_LIFT_INV_INTERP;
 "QUOT_LIFT_RHS_INTERP",QUOT_LIFT_RHS_INTERP;
 "QUOT_MK_FIT_DOMAINS",QUOT_MK_FIT_DOMAINS];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[QUOT RULE VALUES VERIFIED] %s\n%!" name) quot_rule_values_theorems;;
