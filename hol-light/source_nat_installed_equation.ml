(* A checked pre-insertion comparison proves the actual installed equation,
   using the same-type membership established by the stored signatures. *)
open Con_leche;;
open Spine_model;;
open Graded_kernel;;
open Source_syntax;;
open Source_constants;;
open Source_value_install;;
open Source_nat_equations;;
open Source_nat_context;;
open Source_nat_fragment;;
open Source_nat_reading;;
open Source_nat_reading_grade;;
open Source_nat_equation_typing;;
open Source_nat_install_context;;
let SOURCE_NAT_INSTALLED_EQUATION = prove
 (`!S cval env cv value hint phi rho a b. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName (ESort(LSucc LZero)) /\ ~(cv_name cv=natName) /\
   cv_lparams cv=[] /\ source_closedWithParams [] value /\ GradedDenoted S cval env value phi rho /\
   source_natFragment a /\ source_natFragment b /\
   source_defeqClaim S cval env phi 2 (source_substConst0(cv_name cv)value a)(source_substConst0(cv_name cv)value b) /\
   GSat S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)) source_natEquationContext phi rho /\
   source_natEquationTyped S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(a,b) ==>
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 a)phi rho=
   interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
     (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 b)phi rho`,
  let ne=`MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env)` in
  let nv=`extend_cval(cv_name cv)(source_valueReading S cval env value)cval` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_natEquationTyped S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(a,b)` THEN
  REWRITE_TAC[SOURCE_NAT_EQUATION_TYPED; FST; SND] THEN DISCH_THEN(X_CHOOSE_THEN `t:kname` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:st_ops`;nv;ne;`source_natEquationContext`;`source_readAt 2 a`;`EConst t []`;`phi:kname->num`;`rho:num->V`] GINFER_AT) THEN
  MP_TAC(ISPECL [`S:st_ops`;nv;ne;`source_natEquationContext`;`source_readAt 2 b`;`EConst t []`;`phi:kname->num`;`rho:num->V`] GINFER_AT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 a)phi rho=
    interp S cval env (source_readAt 2(source_substConst0(cv_name cv)value a))phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_DEFINITION_READING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(source_readAt 2 b)phi rho=
    interp S cval env (source_readAt 2(source_substConst0(cv_name cv)value b))phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAT_DEFINITION_READING THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NAT_CONTEXT_EQUATION THEN
  EXISTS_TAC `interp S (extend_cval(cv_name cv)(source_valueReading S cval env value)cval)
    (MK_env(CONS(CIDefn cv value hint)(env_consts env))(env_tables env))(EConst t [])phi (rho:num->V)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_NAT_SUBSTITUTED_SHAPE];
    ASM_MESON_TAC[SOURCE_NAT_SUBSTITUTED_SHAPE];
    ASM_MESON_TAC[SOURCE_NAT_SUBSTITUTED_SHAPE];
    ASM_MESON_TAC[SOURCE_NAT_SUBSTITUTED_SHAPE];
    MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`CIDefn cv value hint`;
      `source_valueReading S cval env value`;`phi:kname->num`;`rho:num->V`] SOURCE_NAT_CONTEXT_BACK) THEN
    ASM_REWRITE_TAC[ci_name; toConstantVal];
    MATCH_MP_TAC SOURCE_NAT_DEFINITION_GRADE THEN MAP_EVERY EXISTS_TAC [`hint:reducibility_hint`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_NAT_DEFINITION_GRADE THEN MAP_EVERY EXISTS_TAC [`hint:reducibility_hint`] THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;
let source_nat_installed_equation_theorems = [
 "SOURCE_NAT_INSTALLED_EQUATION",SOURCE_NAT_INSTALLED_EQUATION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT INSTALLED EQUATION VERIFIED] %s\n%!" name) source_nat_installed_equation_theorems;;
