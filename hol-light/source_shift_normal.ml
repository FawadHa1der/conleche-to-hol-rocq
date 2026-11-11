(* Exact outer weak-head normalization under depth renaming, including
   recursive native and delta continuations and budget-exhaustion errors. *)
open Con_leche;;
open Source_whnf_loop;;
open Source_shift_calls;;
open Source_shift_reduction;;
open Source_shift_native;;
open Source_normal_frames;;
let SOURCE_DEPTH_WHNF_STEP = prove
 (`!env r p d k k' e. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d e /\
   (!v. source_frame d v ==> k'(source_depthShift p v)=source_depthMap(source_depthShift p)(k v)) ==>
   source_whnfStep r env(SUC d)k'(source_depthShift p e)=
    source_depthMap(source_depthShift p)(source_whnfStep r env d k e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_WHNF_STEP] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `e1:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d e1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_REDUCE_NAT THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `step:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `e2:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP] THENL
   [ASM_SIMP_TAC[SOURCE_DEPTH_UNFOLD_DEFINITION] THEN
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `e2:kexpr` ASSUME_TAC)(ISPEC `source_unfoldDefinition env e1`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP] THEN ASM_MESON_TAC[SOURCE_DELTA_OUTPUT_FRAME];
    ASM_MESON_TAC[SOURCE_NATIVE_OUTPUT_FRAME]]);;
let SOURCE_DEPTH_WHNF_LOOP = prove
 (`!n env r p d e. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\ p<=d /\ source_frame d e ==>
   source_whnfLoop r env(SUC d)n(source_depthShift p e)=
    source_depthMap(source_depthShift p)(source_whnfLoop r env d n e)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_WHNF_LOOP;SOURCE_FAIL;SOURCE_DEPTH_MAP] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_WHNF_STEP THEN ASM_MESON_TAC[]);;
let SOURCE_DEPTH_WHNF_BODY = prove
 (`!env r. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env ==>
   source_unaryShift(source_whnfBody r env)`,
  REWRITE_TAC[SOURCE_UNARY_SHIFT;SOURCE_WHNF_BODY] THEN MESON_TAC[SOURCE_DEPTH_WHNF_LOOP]);;
let source_shift_normal_theorems = [
 "SOURCE_DEPTH_WHNF_STEP",SOURCE_DEPTH_WHNF_STEP;
 "SOURCE_DEPTH_WHNF_LOOP",SOURCE_DEPTH_WHNF_LOOP;
 "SOURCE_DEPTH_WHNF_BODY",SOURCE_DEPTH_WHNF_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT NORMAL VERIFIED] %s\n%!" name)source_shift_normal_theorems;;
