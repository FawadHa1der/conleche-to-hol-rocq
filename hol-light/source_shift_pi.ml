(* Pi inference shifts the fresh opening and retains both exact universe
   queries, including their original error classification. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_io_app;;
open Source_shift_infer_checks;;
open Source_shift_application;;
let SOURCE_DEPTH_INFER_PI = prove
 (`!env r full p d A body. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d(EForall A body) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(EForall A body))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(EForall A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_PI_PARTS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tt:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_ensureSort r env(SUC d)(source_depthShift p tt)=source_ensureSort r env d tt` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_ENSURE_SORT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN X_GEN_TAC `u:klevel` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING] THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_inst1(EFVar d A)0 body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `p<=SUC d` ASSUME_TAC THENL [ASM_MESON_TAC[LE;LE_TRANS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `bt:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_ensureSort r env(SUC(SUC d))(source_depthShift p bt)=source_ensureSort r env(SUC d)bt` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_ENSURE_SORT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT]);;
let source_shift_pi_theorems = ["SOURCE_DEPTH_INFER_PI",SOURCE_DEPTH_INFER_PI];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT PI VERIFIED] %s\n%!" name)source_shift_pi_theorems;;
