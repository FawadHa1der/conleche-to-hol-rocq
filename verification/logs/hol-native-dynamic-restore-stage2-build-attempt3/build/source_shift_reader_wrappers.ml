(* Exact bounded identity wrappers and proposition-reader telescope operations
   under the source's annotated free-variable shift. *)
open Con_leche;;
open Source_prop_read;;
open Source_prop_inst;;
open Source_prop_wrappers;;
open Source_depth_shift;;
open Source_depth_gap;;
let SOURCE_DEPTH_RESIDUAL = prove
 (`!e p. source_residualPW(source_optionMap(source_depthShift p)e)=source_residualPW e`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr option`(cases "option")) THEN GEN_TAC THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_RESIDUAL_PW] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_LAM_PROJ = prove
 (`!e p k. source_lamProj k(source_depthShift p e)=source_lamProj k e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_LAM_PROJ] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_LAM_PROJ]) THEN ASM_REWRITE_TAC[]);;
let SOURCE_DEPTH_NUM_ARGS = prove
 (`!e p. source_numArgs(source_depthShift p e)=source_numArgs e`,
  REWRITE_TAC[SOURCE_NUM_ARGS_LENGTH;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP]);;
let SOURCE_DEPTH_BINDER_DOM = prove
 (`!k e p. source_binderDom k(source_depthShift p e)=source_optionMap(source_depthShift p)(source_binderDom k e)`,
  INDUCT_TAC THEN GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN GEN_TAC THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_BINDER_DOM;SOURCE_OPTION_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_BINDER_DOM;SOURCE_OPTION_MAP]));;
let SOURCE_DEPTH_UNWRAP = prove
 (`!fuel env e p. source_unwrapIdDefs env fuel(source_depthShift p e)=source_depthShift p(source_unwrapIdDefs env fuel e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_UNWRAP_ID_DEFS;SOURCE_DEPTH_SHIFT_HEAD] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REPEAT(source_reader_match_case_tac THEN REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_GET_D_MAP]);;
let SOURCE_DEPTH_PEEL_WRAPPERS = prove
 (`!k env e p. source_peelPisW env k(source_depthShift p e)=source_optionMap(source_depthShift p)(source_peelPisW env k e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PEEL_PIS_W;SOURCE_DEPTH_UNWRAP;SOURCE_OPTION_MAP];
    REWRITE_TAC[SOURCE_PEEL_SUCC;SOURCE_DEPTH_UNWRAP] THEN
    STRUCT_CASES_TAC(ISPEC `source_unwrapIdDefs env 4 e`(cases "kexpr")) THEN
    ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_OPTION_MAP] THEN
    TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_OPTION_MAP])]);;
let SOURCE_DEPTH_RESIDUAL_PEEL = prove
 (`!env n e p. source_residualPW(source_peelPisW env n(source_depthShift p e))=
   source_residualPW(source_peelPisW env n e)`,
  REWRITE_TAC[SOURCE_DEPTH_PEEL_WRAPPERS;SOURCE_DEPTH_RESIDUAL]);;
let source_shift_reader_wrappers_theorems = [
 "SOURCE_DEPTH_RESIDUAL",SOURCE_DEPTH_RESIDUAL;
 "SOURCE_DEPTH_LAM_PROJ",SOURCE_DEPTH_LAM_PROJ;
 "SOURCE_DEPTH_NUM_ARGS",SOURCE_DEPTH_NUM_ARGS;
 "SOURCE_DEPTH_BINDER_DOM",SOURCE_DEPTH_BINDER_DOM;
 "SOURCE_DEPTH_UNWRAP",SOURCE_DEPTH_UNWRAP;
 "SOURCE_DEPTH_PEEL_WRAPPERS",SOURCE_DEPTH_PEEL_WRAPPERS;
 "SOURCE_DEPTH_RESIDUAL_PEEL",SOURCE_DEPTH_RESIDUAL_PEEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT READER WRAPPERS VERIFIED] %s\n%!" name)source_shift_reader_wrappers_theorems;;
