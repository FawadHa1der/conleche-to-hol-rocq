(* Stored delta unfolding and exact source spine operations commute with
   depth shifting. Stored closure is obtained from the declaration invariant. *)
open Con_leche;;
open Source_iota;;
open Source_delta;;
open Source_value_scope;;
open Source_shift_leaves;;
let SOURCE_DEPTH_INST_SPINE = prove
 (`!xs p t e. source_depthShift p(source_instSpine xs t e)=
   source_instSpine(MAP(source_depthShift p)xs)t(source_depthShift p e)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INST_SPINE;MAP;SOURCE_DEPTH_SHIFT_INST]);;
let SOURCE_DEPTH_PI_RESIDUAL = prove
 (`!xs ty p. source_piResidual(MAP(source_depthShift p)xs)(source_depthShift p ty)=
   source_optionMap(source_depthShift p)(source_piResidual xs ty)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MAP;SOURCE_PI_RESIDUAL;SOURCE_OPTION_MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PI_RESIDUAL;SOURCE_DEPTH_SHIFT;MAP;SOURCE_OPTION_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_RESIDUAL;SOURCE_OPTION_MAP]) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_DEPTH_SHIFT_INST]);;
let SOURCE_DEPTH_HEAD_HINT = prove
 (`!env e p. source_headHint env(source_depthShift p e)=source_headHint env e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_HEAD_HINT;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_UNFOLDABLE = prove
 (`!env e p. source_unfoldableHead env(source_depthShift p e) <=> source_unfoldableHead env e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_UNFOLDABLE_HEAD;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_UNFOLDABLE_AT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_UNFOLDABLE_AT]));;
let SOURCE_DEPTH_CTOR_APP = prove
 (`!env e p. source_isCtorApp env(source_depthShift p e) <=> source_isCtorApp env e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_IS_CTOR_APP;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_UNFOLD_INFO = prove
 (`!ci us args p. source_constantScoped ci ==>
   source_unfoldInfo ci us(MAP(source_depthShift p)args)=source_optionMap(source_depthShift p)(source_unfoldInfo ci us args)`,
  MATCH_MP_TAC constant_info_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_UNFOLD_INFO;SOURCE_OPTION_MAP] THEN DISCH_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_SHIFT_APPS;SOURCE_DEPTH_SHIFT_LEVELS]) THEN
  SUBGOAL_THEN `source_fvarRange a1=0` ASSUME_TAC THENL
   [UNDISCH_TAC `source_constantScoped(CIDefn a0 a1 a2)` THEN
    REWRITE_TAC[SOURCE_CONSTANT_SCOPED;const_value;toConstantVal;SOURCE_CLOSED_WITH_PARAMS;injectivity "option"] THEN MESON_TAC[];
    SUBGOAL_THEN `source_depthShift p a1=a1` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN ASM_REWRITE_TAC[LE_0];REFL_TAC]]);;
let SOURCE_DEPTH_UNFOLD_FOUND = prove
 (`!env c us args p. source_envScoped env ==>
   source_unfoldFound(Env_find env c)us(MAP(source_depthShift p)args)=
    source_optionMap(source_depthShift p)(source_unfoldFound(Env_find env c)us args)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)(ISPEC `Env_find env c`(cases "option")) THEN ASM_REWRITE_TAC[SOURCE_UNFOLD_FOUND;SOURCE_OPTION_MAP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_UNFOLD_INFO THEN ASM_MESON_TAC[SOURCE_ENV_SCOPED]);;
let SOURCE_DEPTH_UNFOLD_DEFINITION = prove
 (`!env e p. source_envScoped env ==>
   source_unfoldDefinition env(source_depthShift p e)=source_optionMap(source_depthShift p)(source_unfoldDefinition env e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_UNFOLD_DEFINITION;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT;SOURCE_UNFOLD_HEAD;SOURCE_OPTION_MAP;SOURCE_DEPTH_UNFOLD_FOUND] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_UNFOLD_HEAD;SOURCE_OPTION_MAP]));;
let source_shift_reduction_theorems = [
 "SOURCE_DEPTH_INST_SPINE",SOURCE_DEPTH_INST_SPINE;
 "SOURCE_DEPTH_PI_RESIDUAL",SOURCE_DEPTH_PI_RESIDUAL;
 "SOURCE_DEPTH_HEAD_HINT",SOURCE_DEPTH_HEAD_HINT;
 "SOURCE_DEPTH_UNFOLDABLE",SOURCE_DEPTH_UNFOLDABLE;
 "SOURCE_DEPTH_CTOR_APP",SOURCE_DEPTH_CTOR_APP;
 "SOURCE_DEPTH_UNFOLD_INFO",SOURCE_DEPTH_UNFOLD_INFO;
 "SOURCE_DEPTH_UNFOLD_FOUND",SOURCE_DEPTH_UNFOLD_FOUND;
 "SOURCE_DEPTH_UNFOLD_DEFINITION",SOURCE_DEPTH_UNFOLD_DEFINITION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT REDUCTION VERIFIED] %s\n%!" name)source_shift_reduction_theorems;;
