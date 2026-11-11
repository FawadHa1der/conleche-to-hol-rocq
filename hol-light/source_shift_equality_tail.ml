(* The actual equality tail factored only for structural transport. Its
   fallback preserves both normalization calls and the unchanged-pair guard. *)
open Con_leche;;
open Source_defeq_body;;
open Source_shift_stuck;;
open Source_shift_lazy_projection;;
let SOURCE_EQUALITY_AFTER = new_definition
 `source_equalityAfter mode r env d a b x y =
   if x=a /\ y=b then source_defeqStuck mode r env d a b else source_call_defeq r env d x y`;;
let SOURCE_EQUALITY_FALLBACK = new_definition
 `source_equalityFallback mode r env d a b =
   if ~source_headIsProj a /\ ~source_headIsProj b then source_defeqStuck mode r env d a b else
    source_bind(source_call_whnfcore r F env d a)(\x.
     source_bind(source_call_whnfcore r F env d b)(\y. source_equalityAfter mode r env d a b x y))`;;
let SOURCE_EQUALITY_TAIL = new_definition
 `source_equalityTail mode r env d a b = source_bind(source_defeqProjPair mode r env d a b)
   (\ok. if ok then INR T else source_equalityFallback mode r env d a b)`;;
let SOURCE_DEPTH_NORMALIZE_PAIR = prove
 (`!env r cheap p d a b. !next:kexpr->kexpr->source_error+A. !next':kexpr->kexpr->source_error+A.
   source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b /\
   (!x y. source_frame d x /\ source_frame d y ==> next'(source_depthShift p x)(source_depthShift p y)=next x y) ==>
   source_bind(source_call_whnfcore r cheap env(SUC d)(source_depthShift p a))(\x.
    source_bind(source_call_whnfcore r cheap env(SUC d)(source_depthShift p b))(\y. next' x y))=
   source_bind(source_call_whnfcore r cheap env d a)(\x.
    source_bind(source_call_whnfcore r cheap env d b)(\y. next x y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `x:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `y:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES]);;
let SOURCE_DEPTH_EQUALITY_AFTER = prove
 (`!env r mode p d a b x y. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\
   source_frame d a /\ source_frame d b /\ source_frame d x /\ source_frame d y ==>
   source_equalityAfter mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)
    (source_depthShift p x)(source_depthShift p y)=source_equalityAfter mode r env d a b x y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUALITY_AFTER;SOURCE_DEPTH_SHIFT_INJECTIVE] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_STUCK_BODY;SOURCE_DEPTH_DEFEQ_CALL]);;
let SOURCE_DEPTH_EQUALITY_FALLBACK = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_equalityFallback mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_equalityFallback mode r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUALITY_FALLBACK;SOURCE_DEPTH_PROJECTION_HEAD] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[SOURCE_DEPTH_STUCK_BODY] THEN
  MATCH_MP_TAC SOURCE_DEPTH_NORMALIZE_PAIR THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_DEPTH_EQUALITY_AFTER]);;
let SOURCE_DEPTH_EQUALITY_TAIL = prove
 (`!env r mode p d a b. source_callsShift env r /\ source_callsFrames env r /\ source_envScoped env /\
   p<=d /\ source_frame d a /\ source_frame d b ==>
   source_equalityTail mode r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_equalityTail mode r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_EQUALITY_TAIL] THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_PROJECTION_PAIR;SOURCE_DEPTH_EQUALITY_FALLBACK]);;
let source_shift_equality_tail_theorems = [
 "SOURCE_DEPTH_NORMALIZE_PAIR",SOURCE_DEPTH_NORMALIZE_PAIR;
 "SOURCE_DEPTH_EQUALITY_AFTER",SOURCE_DEPTH_EQUALITY_AFTER;
 "SOURCE_DEPTH_EQUALITY_FALLBACK",SOURCE_DEPTH_EQUALITY_FALLBACK;
 "SOURCE_DEPTH_EQUALITY_TAIL",SOURCE_DEPTH_EQUALITY_TAIL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT EQUALITY TAIL VERIFIED] %s\n%!" name)source_shift_equality_tail_theorems;;
