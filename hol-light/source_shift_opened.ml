(* Common dependent-domain comparison prefix of Pi and lambda comparison. *)
open Con_leche;;
open Source_lambda;;
open Source_shift_infer_guards;;
let SOURCE_OPENED_COMPARE = new_definition
 `source_openedCompare r env d next A1 B1 A2 B2=
   source_bind(source_call_defeq r env d A1 A2)(\ok. if ok then
    next(source_inst1(EFVar d A2)0 B1)(source_inst1(EFVar d A2)0 B2) else INR F)`;;
let SOURCE_OPENED_COMPARE_FRAMES = prove
 (`!d A1 B1 A2 B2. source_frame d(ELam A1 B1) /\ source_frame d(ELam A2 B2) ==>
   source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 B1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 B2)`,
  REWRITE_TAC[SOURCE_FRAME_LAM] THEN MESON_TAC[SOURCE_FRAME_OPEN]);;
let SOURCE_DEPTH_OPENED_COMPARE = prove
 (`!env r p d A1 B1 A2 B2 next next'. source_callsShift env r /\ p<=d /\
   source_frame d(ELam A1 B1) /\ source_frame d(ELam A2 B2) /\
   (!b1 b2. source_frame(SUC d)b1 /\ source_frame(SUC d)b2 ==>
     next'(source_depthShift p b1)(source_depthShift p b2)=next b1 b2) ==>
   source_openedCompare r env(SUC d)next'(source_depthShift p A1)(source_depthShift p B1)(source_depthShift p A2)(source_depthShift p B2)=
   source_openedCompare r env d next A1 B1 A2 B2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 B1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 B2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPENED_COMPARE_FRAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_OPENED_COMPARE] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p A1)(source_depthShift p A2)=source_call_defeq r env d A1 A2`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING]);;
let SOURCE_DEPTH_LAMS_INNER = prove
 (`!env r mode p d b1 b2. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame(SUC d)b1 /\ source_frame(SUC d)b2 ==>
   source_defeqLamsInner mode r env(SUC d)(source_depthShift p b1)(source_depthShift p b2)=
    source_defeqLamsInner mode r env d b1 b2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN `p<=SUC d` ASSUME_TAC THENL
   [ASM_MESON_TAC[LE;LE_TRANS];ALL_TAC] THEN REWRITE_TAC[SOURCE_DEFEQ_LAMS_INNER] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC(SUC d))(source_depthShift p b1)(source_depthShift p b2)=source_call_defeq r env(SUC d)b1 b2`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `t1:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `t2:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let source_shift_opened_theorems = [
 "SOURCE_OPENED_COMPARE_FRAMES",SOURCE_OPENED_COMPARE_FRAMES;
 "SOURCE_DEPTH_OPENED_COMPARE",SOURCE_DEPTH_OPENED_COMPARE;
 "SOURCE_DEPTH_LAMS_INNER",SOURCE_DEPTH_LAMS_INNER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT OPENED VERIFIED] %s\n%!" name)source_shift_opened_theorems;;
