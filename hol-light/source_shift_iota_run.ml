(* Full actual iota dispatch, including arbitrary-major preparation and the
   exact recursor arity/universe guards, under stored syntactic scopes. *)
open Con_leche;;
open Source_major;;
open Source_shift_iota_prepared;;
open Source_shift_major_preparation;;
let SOURCE_RECURSOR_MAJOR_FRAME = prove
 (`!d e mI. source_frame d e /\ LENGTH(getAppArgs e)=mI+1 ==> source_frame d(source_nth mI(getAppArgs e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `mI<LENGTH(getAppArgs e)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD1;LT_SUC_LE;LE_REFL];ASM_MESON_TAC[ALL_MEM;SOURCE_NTH_MEM]]);;
let SOURCE_RUN_IOTA_FRAME = prove
 (`!env r mode d e v. source_callsFrames env r /\ source_ruleRhsScoped env /\ source_frame d e /\
   source_runIota mode r env d e=INR(SOME v) ==> source_frame d v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC_SUCCESS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `cv:constant_val`
   (X_CHOOSE_THEN `mI:num`(X_CHOOSE_THEN `rP:num`(X_CHOOSE_THEN `rules:rec_rule list`
    (X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `source_frame d(source_nth mI(getAppArgs e))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RECURSOR_MAJOR_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PREPARE_MAJOR_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_IOTA_PREPARED_FRAME]);;
let SOURCE_DEPTH_RUN_IOTA = prove
 (`!env r mode p d e. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   source_rulesScoped env /\ source_ruleRhsScoped env /\ p<=d /\ source_frame d e ==>
   source_runIota mode r env(SUC d)(source_depthShift p e)=
   source_depthMap(source_optionMap(source_depthShift p))(source_runIota mode r env d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `!i. LENGTH(getAppArgs e)=i+1 ==> source_frame d(source_nth i(getAppArgs e))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RECURSOR_MAJOR_FRAME];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_RUN_IOTA;SOURCE_IOTA_REC;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP;LET_DEF;LET_END_DEF] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP] THEN NO_TAC) THEN
  REPEAT(source_prepared_match_case_tac THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_OPTION_MAP;SOURCE_DEPTH_NTH] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_PREPARE_MAJOR];ALL_TAC] THEN
  X_GEN_TAC `major:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d major` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PREPARE_MAJOR_FRAME];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_DEPTH_IOTA_PREPARED]);;
let source_shift_iota_run_theorems=[
 "SOURCE_RECURSOR_MAJOR_FRAME",SOURCE_RECURSOR_MAJOR_FRAME;
 "SOURCE_RUN_IOTA_FRAME",SOURCE_RUN_IOTA_FRAME;
 "SOURCE_DEPTH_RUN_IOTA",SOURCE_DEPTH_RUN_IOTA];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT IOTA RUN VERIFIED] %s\n%!" name)source_shift_iota_run_theorems;;
