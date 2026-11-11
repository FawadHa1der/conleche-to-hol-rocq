(* Fresh opening and abstraction in the exact lambda, Pi, and let branches. *)
open Con_leche;;
open Source_inference;;
open Source_frame;;
open Source_io_app;;
open Source_io_let;;
open Source_shift_infer_checks;;
open Source_shift_application;;
let SOURCE_DEPTH_INFER_LAMBDA = prove
 (`!env r full p d A body. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d(ELam A body) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(ELam A body))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(ELam A body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LAM] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  SUBGOAL_THEN
   `(if full then source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(\ty.
      source_bind(source_ensureSort r env(SUC d)ty)(\ignored. INR T)) else INR T)=
    (if full then source_bind(source_call_infer r env d A)(\ty.
      source_bind(source_ensureSort r env d ty)(\ignored. INR T)) else INR T)` SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_DOMAIN_CHECK THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[GSYM SOURCE_DEPTH_OPENING] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_MAP THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_FRAME_OPEN;LE;LE_TRANS];
    REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_DEPTH_SHIFT] THEN ASM_SIMP_TAC[SOURCE_DEPTH_SHIFT_ABSTRACT]]);;
let SOURCE_DEPTH_INFER_LET = prove
 (`!env r full p d A v body. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d(ELet A v body) ==>
   source_inferBody full r env(SUC d)(source_depthShift p(ELet A v body))=
    source_depthMap(source_depthShift p)(source_inferBody full r env d(ELet A v body))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FRAME_LET_PARTS] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_INFER_BODY] THEN
  SUBGOAL_THEN
   `(if full then source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(\tt.
      source_bind(source_ensureSort r env(SUC d)tt)(\ignored.
       source_bind(source_call_infer r env(SUC d)(source_depthShift p v))(\tv.
        source_bind(source_call_defeq r env(SUC d)tv(source_depthShift p A))
         (\eq. source_guard eq SourceInvalid SourceParameterMismatch)))) else INR T)=
    (if full then source_bind(source_call_infer r env d A)(\tt.
      source_bind(source_ensureSort r env d tt)(\ignored.
       source_bind(source_call_infer r env d v)(\tv.
        source_bind(source_call_defeq r env d tv A)(\eq. source_guard eq SourceInvalid SourceParameterMismatch)))) else INR T)` SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_DEPTH_LET_CHECK THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_UNCHANGED THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM SOURCE_DEPTH_SHIFT_INST] THEN
  ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_FRAME_INSTANTIATE]);;
let source_shift_binders_theorems = [
 "SOURCE_DEPTH_INFER_LAMBDA",SOURCE_DEPTH_INFER_LAMBDA;
 "SOURCE_DEPTH_INFER_LET",SOURCE_DEPTH_INFER_LET];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT BINDERS VERIFIED] %s\n%!" name)source_shift_binders_theorems;;
