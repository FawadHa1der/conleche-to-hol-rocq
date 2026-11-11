(* The bounded source loop retains frames on its stuck pair, including every
   continued delta step. Literal/native verdicts carry no pair. *)
open Con_leche;;
open Source_defeq_body;;
open Source_lazy_step_frames;;
let SOURCE_LAZY_FRAMED = new_recursive_definition source_lazy_result_RECURSION
 `(!d v. source_lazyFramed d(SourceLazyVerdict v) <=> T) /\
  (!d a b. source_lazyFramed d(SourceLazyStuck a b) <=> source_frame d a /\ source_frame d b)`;;
let SOURCE_LAZY_FRAME_RESULT = new_definition
 `source_lazyFrameResult d(res:source_error+source_lazy_result) <=> !q. res=INR q ==> source_lazyFramed d q`;;
let SOURCE_LAZY_FRAME_RESULT_CASES = prove
 (`(!d err. source_lazyFrameResult d(INL err)) /\
   (!d q. source_lazyFrameResult d(INR q) <=> source_lazyFramed d q)`,
  REWRITE_TAC[SOURCE_LAZY_FRAME_RESULT;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_LAZY_FRAME_BIND = prove
 (`!d. !x:source_error+A. !k:A->source_error+source_lazy_result.
   source_lazyFrameResult d(source_bind x k) <=> !a. x=INR a ==> source_lazyFrameResult d(k a)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:source_error+A`(cases "sum")) THEN
  REWRITE_TAC[SOURCE_BIND;SOURCE_LAZY_FRAME_RESULT_CASES;injectivity "sum";distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_LAZY_DELTA_LOOP_FRAMES = prove
 (`!n env r mode d a b. source_callsFrames env r /\ source_envScoped env /\
   source_frame d a /\ source_frame d b ==>
   source_lazyFrameResult d(source_lazyDeltaReduction mode r env d n a b)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LAZY_DELTA_REDUCTION;SOURCE_FAIL;SOURCE_LAZY_FRAME_RESULT_CASES] THEN
  STRIP_TAC THEN REWRITE_TAC[SOURCE_LAZY_FRAME_BIND] THEN
  X_GEN_TAC `off:bool option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)(ISPEC `off:bool option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_LAZY_FRAME_RESULT_CASES;SOURCE_LAZY_FRAMED;SOURCE_LAZY_FRAME_BIND] THEN
  X_GEN_TAC `an:kexpr option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `a2:kexpr` SUBST_ALL_TAC)(ISPEC `an:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_LAZY_FRAME_BIND;SOURCE_LAZY_FRAME_RESULT_CASES;SOURCE_LAZY_FRAMED] THEN
  X_GEN_TAC `bn:kexpr option` THEN DISCH_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `b2:kexpr` SUBST_ALL_TAC)(ISPEC `bn:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_LAZY_FRAME_BIND;SOURCE_LAZY_FRAME_RESULT_CASES;SOURCE_LAZY_FRAMED] THEN
  X_GEN_TAC `q:source_delta_step` THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_deltaFramed d q` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAZY_DELTA_STEP_FRAMES;SOURCE_DELTA_FRAME_RESULT];ALL_TAC] THEN
  UNDISCH_TAC `source_deltaFramed d q` THEN
  STRUCT_CASES_TAC(ISPEC `q:source_delta_step`(cases "source_delta_step")) THEN
  ASM_REWRITE_TAC[SOURCE_LAZY_FRAME_RESULT_CASES;SOURCE_LAZY_FRAMED] THEN
  ASM_MESON_TAC[SOURCE_DELTA_FRAMED]);;
let source_lazy_loop_frames_theorems = [
 "SOURCE_LAZY_FRAME_RESULT_CASES",SOURCE_LAZY_FRAME_RESULT_CASES;
 "SOURCE_LAZY_FRAME_BIND",SOURCE_LAZY_FRAME_BIND;
 "SOURCE_LAZY_DELTA_LOOP_FRAMES",SOURCE_LAZY_DELTA_LOOP_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE LAZY LOOP FRAMES VERIFIED] %s\n%!" name)source_lazy_loop_frames_theorems;;
