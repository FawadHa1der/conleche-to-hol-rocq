(* Exact quick equality retains the universe, literal, Pi, and bounded
   lambda branches while fresh free-variable levels are renamed. *)
open Con_leche;;
open Source_quick;;
open Source_shift_lambdas;;
let SOURCE_DEPTH_PI_QUICK_BRANCH = prove
 (`!env r p d A1 B1 A2 B2. source_callsShift env r /\ p<=d /\
   source_frame d(EForall A1 B1) /\ source_frame d(EForall A2 B2) ==>
   source_bind(source_call_defeq r env(SUC d)(source_depthShift p A1)(source_depthShift p A2))(\ok.
    if ok then source_bind(source_call_defeq r env(SUC(SUC d))
     (source_inst1(EFVar(SUC d)(source_depthShift p A2))0(source_depthShift p B1))
     (source_inst1(EFVar(SUC d)(source_depthShift p A2))0(source_depthShift p B2)))(\ob. INR(SOME ob)) else INR(SOME F))=
   source_bind(source_call_defeq r env d A1 A2)(\ok.
    if ok then source_bind(source_call_defeq r env(SUC d)(source_inst1(EFVar d A2)0 B1)
     (source_inst1(EFVar d A2)0 B2))(\ob. INR(SOME ob)) else INR(SOME F))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 B1) /\ source_frame(SUC d)(source_inst1(EFVar d A2)0 B2)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p A1)(source_depthShift p A2)=source_call_defeq r env d A1 A2`
   SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT;LE;LE_TRANS]);;
let SOURCE_DEPTH_QUICK_DEFEQ = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_quickDefEq mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_quickDefEq mode r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_QUICK_DEFEQ;SOURCE_DEPTH_SHIFT_INJECTIVE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_frame d a` THEN UNDISCH_TAC `source_frame d b` THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN REPEAT STRIP_TAC THEN
  TRY(REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  FIRST[MATCH_MP_TAC SOURCE_DEPTH_PI_QUICK_BRANCH;
   AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_LAMBDAS] THEN ASM_REWRITE_TAC[]);;
let source_shift_quick_theorems = [
 "SOURCE_DEPTH_PI_QUICK_BRANCH",SOURCE_DEPTH_PI_QUICK_BRANCH;
 "SOURCE_DEPTH_QUICK_DEFEQ",SOURCE_DEPTH_QUICK_DEFEQ];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT QUICK VERIFIED] %s\n%!" name)source_shift_quick_theorems;;
