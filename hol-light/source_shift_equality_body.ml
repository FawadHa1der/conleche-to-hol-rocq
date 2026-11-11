(* The complete pinned equality body is transported through its real
   normalized operands. Recursive-call frame/shift laws remain explicit until
   the concrete six-slot knot induction discharges them. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_equality_tail;;
open Source_lazy_loop_frames;;
let SOURCE_EQUALITY_BODY_TAIL = prove
 (`!mode r env d a b. source_defeqBody mode r env d a b = if a=b then INR T else
   source_bind(if source_isBoolTrue b /\ (source_eagerMode mode \/ source_fvarRange a=0)
    then source_boolTrueShortcut r env d a else INR F)(\bt.
    if bt then INR T else source_bind(source_quickDefEq mode r env d a b)(\q. match q with
     SOME v -> INR v | NONE -> source_bind(source_propIrrel r env d a b)(\pi. if pi then INR T else
      source_bind(source_call_whnfcore r T env d a)(\a'. source_bind(source_call_whnfcore r T env d b)(\b'.
       source_bind(source_quickDefEq mode r env d a' b')(\q'. match q' with SOME v -> INR v | NONE ->
        source_bind(source_lazyDeltaReduction mode r env d source_defeqLoopFuel a' b')(\lazy.
         match lazy with SourceLazyVerdict v -> INR v | SourceLazyStuck a1 b1 -> source_equalityTail mode r env d a1 b1)))))))`,
  REWRITE_TAC[SOURCE_DEFEQ_BODY;SOURCE_EQUALITY_TAIL;SOURCE_EQUALITY_FALLBACK;SOURCE_EQUALITY_AFTER]);;
let SOURCE_DEPTH_EQUALITY_BODY = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_defeqBody mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_defeqBody mode r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUALITY_BODY_TAIL;SOURCE_DEPTH_SHIFT_INJECTIVE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_IS_BOOL_TRUE;SOURCE_DEPTH_NO_FVAR;SOURCE_DEPTH_BOOL_SHORTCUT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `bt:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_QUICK_DEFEQ] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `q:bool option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)(ISPEC `q:bool option`(cases "option")) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_PROP_IRREL] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `pi:bool` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_NORMALIZE_PAIR THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:kexpr`;`y:kexpr`] THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_QUICK_DEFEQ] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_EQUAL THEN X_GEN_TAC `q':bool option` THEN DISCH_TAC THEN BETA_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `v:bool` SUBST_ALL_TAC)(ISPEC `q':bool option`(cases "option")) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_lazyDepthShift p` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_LAZY_DELTA_LOOP THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  X_GEN_TAC `q:source_lazy_result` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_lazyFramed d q` MP_TAC THENL
   [ASM_MESON_TAC[SOURCE_LAZY_DELTA_LOOP_FRAMES;SOURCE_LAZY_FRAME_RESULT];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `q:source_lazy_result`(cases "source_lazy_result")) THEN
  REWRITE_TAC[SOURCE_LAZY_DEPTH_SHIFT;SOURCE_LAZY_FRAMED] THEN
  STRIP_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_EQUALITY_TAIL THEN ASM_REWRITE_TAC[]);;
let source_shift_equality_body_theorems = [
 "SOURCE_EQUALITY_BODY_TAIL",SOURCE_EQUALITY_BODY_TAIL;
 "SOURCE_DEPTH_EQUALITY_BODY",SOURCE_DEPTH_EQUALITY_BODY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT EQUALITY BODY VERIFIED] %s\n%!" name)source_shift_equality_body_theorems;;
