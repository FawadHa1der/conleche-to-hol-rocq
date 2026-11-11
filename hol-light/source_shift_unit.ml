(* The source unit certificate retains both inference/normalization queries,
   its reserved basis guards, and the explicit Pi rejection on the right. *)
open Con_leche;;
open Source_certificates;;
open Source_shift_calls;;
open Source_shift_structure;;
open Source_shift_proof_irrel;;
let SOURCE_DEPTH_UNIT_RESULT = prove
 (`!env r p d a b. source_callsShift env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   (match source_depthShift p b with EForall A B -> INR F
    | _ -> source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b))=
   (match b with EForall A B -> INR F | _ -> source_call_defeq r env d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_call_defeq r env d a b` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN MESON_TAC[]);;
let SOURCE_DEPTH_STRUCT_UNIT = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_structUnitCert r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_structUnitCert r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_STRUCT_UNIT_CERT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `ta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d ta` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `wta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d wta` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn wta`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  source_reader_match_case_tac THEN REWRITE_TAC[] THEN source_reader_match_case_tac THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tb` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `wtb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_UNIT_RESULT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_STUCK_IRREL = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_stuckIrrel r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_stuckIrrel r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_STUCK_IRREL] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_STRUCT_ETA;SOURCE_DEPTH_STRUCT_UNIT;SOURCE_DEPTH_PROOF_IRREL]);;
let source_shift_unit_theorems = [
 "SOURCE_DEPTH_UNIT_RESULT",SOURCE_DEPTH_UNIT_RESULT;
 "SOURCE_DEPTH_STRUCT_UNIT",SOURCE_DEPTH_STRUCT_UNIT;
 "SOURCE_DEPTH_STUCK_IRREL",SOURCE_DEPTH_STUCK_IRREL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT UNIT VERIFIED] %s\n%!" name)source_shift_unit_theorems;;
