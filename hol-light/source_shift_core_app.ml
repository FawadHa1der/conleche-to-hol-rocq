(* Core application normalization consumes the actual iota result. The
   lambda case keeps the original substitution and recursive core call. *)
open Con_leche;;
open Source_whnf_core;;
open Source_shift_iota_run;;
let SOURCE_CORE_IOTA_TAIL = new_definition
 `source_coreIotaTail mode r env cheap d f a = source_bind(source_runIota mode r env d(EApp f a))(\step.
   match step with SOME out -> source_call_whnfcore r cheap env d out | NONE -> INR(EApp f a))`;;
let SOURCE_CORE_APP_TAIL_REFERENCE = prove
 (`!mode r env cheap d f a. source_whnfCoreApp mode r env cheap d f a = match f with
   ELam ty body -> source_call_whnfcore r cheap env d(source_inst1 a 0 body) | _ -> source_coreIotaTail mode r env cheap d f a`,
  REWRITE_TAC[SOURCE_WHNF_CORE_APP;SOURCE_CORE_IOTA_TAIL]);;
let SOURCE_CORE_IOTA_TAIL_FRAME = prove
 (`!env r mode cheap d f a v. source_callsFrames env r /\ source_ruleRhsScoped env /\
   source_frame d f /\ source_frame d a /\ source_coreIotaTail mode r env cheap d f a=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CORE_IOTA_TAIL;SOURCE_BIND_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `step:kexpr option`(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[injectivity "sum"] THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_RUN_IOTA_FRAME;SOURCE_FRAME_APP]);;
let SOURCE_DEPTH_CORE_IOTA_TAIL = prove
 (`!env r mode cheap p d f a. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_rulesScoped env /\ source_ruleRhsScoped env /\ p<=d /\ source_frame d f /\ source_frame d a ==>
   source_coreIotaTail mode r env cheap(SUC d)(source_depthShift p f)(source_depthShift p a)=
   source_depthMap(source_depthShift p)(source_coreIotaTail mode r env cheap d f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CORE_IOTA_TAIL] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_optionMap(source_depthShift p)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`mode:source_mode`;`p:num`;`d:num`;`EApp f a`]SOURCE_DEPTH_RUN_IOTA) THEN
    ASM_REWRITE_TAC[SOURCE_FRAME_APP;SOURCE_DEPTH_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `step:kexpr option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `out:kexpr` SUBST_ALL_TAC)(ISPEC `step:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_RUN_IOTA_FRAME;SOURCE_FRAME_APP]);;
let SOURCE_CORE_APP_FRAME = prove
 (`!env r mode cheap d f a v. source_callsFrames env r /\ source_ruleRhsScoped env /\
   source_frame d f /\ source_frame d a /\ source_whnfCoreApp mode r env cheap d f a=INR v ==> source_frame d v`,
  REPEAT GEN_TAC THEN STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `f:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CORE_APP_TAIL_REFERENCE] THEN
  TRY(MESON_TAC[SOURCE_CORE_IOTA_TAIL_FRAME] THEN NO_TAC) THEN
  REWRITE_TAC[SOURCE_FRAME_LAM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_inst1 a 0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_CORE_APP = prove
 (`!env r mode cheap p d f a. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_rulesScoped env /\ source_ruleRhsScoped env /\ p<=d /\ source_frame d f /\ source_frame d a ==>
   source_whnfCoreApp mode r env cheap(SUC d)(source_depthShift p f)(source_depthShift p a)=
   source_depthMap(source_depthShift p)(source_whnfCoreApp mode r env cheap d f a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`r:source_calls`;`mode:source_mode`;`cheap:bool`;`p:num`;`d:num`;`f:kexpr`;`a:kexpr`]
   SOURCE_DEPTH_CORE_IOTA_TAIL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `source_frame d f` THEN
  STRUCT_CASES_THEN SUBST_ALL_TAC(ISPEC `f:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_DEPTH_SHIFT]) THEN
  REWRITE_TAC[SOURCE_CORE_APP_TAIL_REFERENCE;SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_REWRITE_TAC[SOURCE_FRAME_LAM;GSYM SOURCE_DEPTH_SHIFT_INST] THEN
  STRIP_TAC THEN SUBGOAL_THEN `source_frame d(source_inst1 a 0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_INSTANTIATE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT]);;
let source_shift_core_app_theorems=[
 "SOURCE_CORE_APP_TAIL_REFERENCE",SOURCE_CORE_APP_TAIL_REFERENCE;
 "SOURCE_CORE_IOTA_TAIL_FRAME",SOURCE_CORE_IOTA_TAIL_FRAME;
 "SOURCE_DEPTH_CORE_IOTA_TAIL",SOURCE_DEPTH_CORE_IOTA_TAIL;
 "SOURCE_CORE_APP_FRAME",SOURCE_CORE_APP_FRAME;
 "SOURCE_DEPTH_CORE_APP",SOURCE_DEPTH_CORE_APP];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT CORE APP VERIFIED] %s\n%!" name)source_shift_core_app_theorems;;
