(* The actual full-inference guard computations preserve fresh-depth shifts.
   Recursive structural hypotheses include errors, not merely successes. *)
open Con_leche;;
open Source_inference;;
open Source_shift_calls;;
open Source_shift_infer_guards;;
open Source_shift_eager;;
let SOURCE_DEPTH_INFER_SORT = prove
 (`!env r p d A. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d A ==>
   source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(source_ensureSort r env(SUC d))=
   source_bind(source_call_infer r env d A)(source_ensureSort r env d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_ENSURE_SORT THEN
    ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]]);;
let SOURCE_DEPTH_DOMAIN_CHECK = prove
 (`!env r p d A. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d A ==>
   source_bind(source_call_infer r env(SUC d)(source_depthShift p A))(\ty.
    source_bind(source_ensureSort r env(SUC d)ty)(\ignored. INR T))=
   source_bind(source_call_infer r env d A)(\ty.
    source_bind(source_ensureSort r env d ty)(\ignored. INR T))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `source_ensureSort r env(SUC d)(source_depthShift p a)=source_ensureSort r env d a` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_DEPTH_ENSURE_SORT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];REFL_TAC]]);;
let SOURCE_DEPTH_ARGUMENT_CHECK = prove
 (`!env r p d a ty. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d ty ==>
   source_bind(source_call_infer r env(SUC d)(source_depthShift p a))(\ta.
    source_bind(source_defeqArg r env(SUC d)(source_depthShift p a)ta(source_depthShift p ty))
     (\eq. source_guard eq SourceInvalid SourceParameterMismatch))=
   source_bind(source_call_infer r env d a)(\ta.
    source_bind(source_defeqArg r env d a ta ty)(\eq. source_guard eq SourceInvalid SourceParameterMismatch))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
    X_GEN_TAC `ta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `source_defeqArg r env(SUC d)(source_depthShift p a)(source_depthShift p ta)(source_depthShift p ty)=
      source_defeqArg r env d a ta ty` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_DEPTH_DEFEQ_ARG THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];REFL_TAC]]);;
let SOURCE_DEPTH_LET_CHECK = prove
 (`!env r p d ty v. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d ty /\ source_frame d v ==>
   source_bind(source_call_infer r env(SUC d)(source_depthShift p ty))(\tt.
    source_bind(source_ensureSort r env(SUC d)tt)(\ignored.
     source_bind(source_call_infer r env(SUC d)(source_depthShift p v))(\tv.
      source_bind(source_call_defeq r env(SUC d)tv(source_depthShift p ty))
       (\eq. source_guard eq SourceInvalid SourceParameterMismatch))))=
   source_bind(source_call_infer r env d ty)(\tt.
    source_bind(source_ensureSort r env d tt)(\ignored.
     source_bind(source_call_infer r env d v)(\tv.
      source_bind(source_call_defeq r env d tv ty)(\eq. source_guard eq SourceInvalid SourceParameterMismatch))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN
  EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
    X_GEN_TAC `tt:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `source_ensureSort r env(SUC d)(source_depthShift p tt)=source_ensureSort r env d tt` SUBST1_TAC THENL
     [MATCH_MP_TAC SOURCE_DEPTH_ENSURE_SORT THEN ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
    MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
      X_GEN_TAC `tv:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `source_call_defeq r env(SUC d)(source_depthShift p tv)(source_depthShift p ty)=
        source_call_defeq r env d tv ty` SUBST1_TAC THENL
       [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];REFL_TAC]]]);;
let source_shift_infer_checks_theorems = [
 "SOURCE_DEPTH_INFER_SORT",SOURCE_DEPTH_INFER_SORT;
 "SOURCE_DEPTH_DOMAIN_CHECK",SOURCE_DEPTH_DOMAIN_CHECK;
 "SOURCE_DEPTH_ARGUMENT_CHECK",SOURCE_DEPTH_ARGUMENT_CHECK;
 "SOURCE_DEPTH_LET_CHECK",SOURCE_DEPTH_LET_CHECK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT INFER CHECKS VERIFIED] %s\n%!" name)source_shift_infer_checks_theorems;;
