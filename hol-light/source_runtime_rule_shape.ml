(* Closed stored right-hand sides introduce no source variable leaves.
   The exact returned application inherits frames and leaves from the
   original arguments and the executed major preparation. *)
open Con_leche;;
open Source_bulk_syntax;;
open Source_nat_reduction;;
open Source_projection_run;;
open Source_syntax;;
open Source_constants;;
open Source_rule_scope;;
open Source_identity_unwrap;;
open Source_shift_iota_run;;
open Source_iota;;
open Plain_rule;;
let SOURCE_RUNTIME_ARGUMENT_LEAVES = prove
 (`!e. ALL(\a. source_leavesSub a e)(getAppArgs e)`,
  GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`getAppArgs e`;`getAppFn e`;`a:kexpr`]SOURCE_SPINE_ARG_SUB) THEN
  ASM_REWRITE_TAC[MKAPPN_GETAPP]);;
let SOURCE_CLOSED_HEAD_APPLICATION_SUB = prove
 (`!head args e. source_fvarRange head=0 /\ ALL(\a. source_leavesSub a e)args ==>
   source_leavesSub(mkAppN head args)e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_SPINE_LEAVES;GSYM ALL_MEM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SOURCE_ZERO_RANGE_LEAVES;MEM] THEN ASM_MESON_TAC[]);;
let SOURCE_RUNTIME_RULE_APPLICATION_SHAPE = prove
 (`!d e prepared mI rp np rhs lps us out.
   source_frame d e /\ source_frame d prepared /\
   source_leavesSub prepared(source_nth mI(getAppArgs e)) /\ LENGTH(getAppArgs e)=mI+1 /\
   source_fvarRange rhs=0 /\ source_bvarBound rhs=0 /\
   out=mkAppN(source_instantiateLevels lps us rhs)
     (APPEND(rule_take rp(getAppArgs e))(rule_drop np(getAppArgs prepared))) ==>
   source_frame d out /\ source_leavesSub out e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(getAppArgs e) /\ ALL(source_frame d)(getAppArgs prepared)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP];ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesSub(source_nth mI(getAppArgs e))e` ASSUME_TAC THENL
   [MP_TAC(SPEC `e:kexpr`SOURCE_RUNTIME_ARGUMENT_LEAVES) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_NTH_MEM THEN
    ASM_REWRITE_TAC[GSYM ADD1;LT_SUC_LE;LE_REFL];ALL_TAC] THEN
  SUBGOAL_THEN `source_leavesSub prepared e` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LEAVES_SUB_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\a. source_leavesSub a e)(getAppArgs prepared)` ASSUME_TAC THENL
   [MP_TAC(SPEC `prepared:kexpr`SOURCE_RUNTIME_ARGUMENT_LEAVES) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_LEAVES_SUB_TRANS];ALL_TAC] THEN
  REWRITE_TAC[ASSUME `out=mkAppN(source_instantiateLevels lps us rhs)
    (APPEND(rule_take rp(getAppArgs e))(rule_drop np(getAppArgs prepared)))`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FRAME_MKAPPN;ALL_APPEND] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_CLOSED_LEVELS_FRAME THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[RULE_ALL_TAKE_DROP]];
    MATCH_MP_TAC SOURCE_CLOSED_HEAD_APPLICATION_SUB THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;ALL_APPEND] THEN
    ASM_MESON_TAC[SOURCE_RUNTIME_ARGUMENT_LEAVES;RULE_ALL_TAKE_DROP]]);;
let source_runtime_rule_shape_theorems=[
 "SOURCE_RUNTIME_ARGUMENT_LEAVES",SOURCE_RUNTIME_ARGUMENT_LEAVES;
 "SOURCE_CLOSED_HEAD_APPLICATION_SUB",SOURCE_CLOSED_HEAD_APPLICATION_SUB;
 "SOURCE_RUNTIME_RULE_APPLICATION_SHAPE",SOURCE_RUNTIME_RULE_APPLICATION_SHAPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RUNTIME RULE SHAPE VERIFIED] %s\n%!" name)source_runtime_rule_shape_theorems;;
