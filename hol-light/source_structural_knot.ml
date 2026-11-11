(* Close frame preservation and annotated-depth transport at the actual
   six-slot source knot. The remaining premises are stored syntactic scopes;
   no recursive semantic callback or replacement checker is assumed. *)
open Con_leche;;
open Source_knot;;
open Source_shift_core_body;;
open Source_shift_equality_body;;
open Source_shift_normal;;
open Source_inference_frames;;
let SOURCE_STRUCTURAL_KNOT_FRAMES = prove
 (`!fuel env mode. source_envScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env ==>
   source_callsFrames env(source_pureKnot mode fuel)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[SOURCE_KNOT_ZERO_SHIFT_FRAMES];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsFrames env(source_pureKnot mode fuel)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_KNOT_CORE_SLOT;SOURCE_KNOT_WHNF_SLOT;
   SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_IO_SLOT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CORE_BODY_FRAME];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_FRAMES] SOURCE_WHNF_BODY_FRAMES];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_FRAMES] SOURCE_INFER_FULL_FRAMES];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_FRAMES] SOURCE_INFER_ONLY_FRAMES]]);;
let SOURCE_STRUCTURAL_KNOT_SHIFT = prove
 (`!fuel env mode. source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env ==>
   source_callsShift env(source_pureKnot mode fuel)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [MESON_TAC[SOURCE_KNOT_ZERO_SHIFT_FRAMES];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_callsShift env(source_pureKnot mode fuel) /\ source_callsShift env(source_pureKnot(source_toEager mode)fuel) /\
   source_callsFrames env(source_pureKnot mode fuel) /\ source_callsFrames env(source_pureKnot(source_toEager mode)fuel)`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_STRUCTURAL_KNOT_FRAMES];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT;SOURCE_BINARY_SHIFT;SOURCE_KNOT_CORE_SLOT;SOURCE_KNOT_WHNF_SLOT;
   SOURCE_KNOT_INFER_SLOT;SOURCE_KNOT_DEFEQ_SLOT;SOURCE_KNOT_EAGER_SLOT;SOURCE_KNOT_IO_SLOT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_DEPTH_CORE_BODY];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_SHIFT] SOURCE_DEPTH_WHNF_BODY];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_SHIFT] SOURCE_DEPTH_INFER_FULL];
    ASM_MESON_TAC[SOURCE_DEPTH_EQUALITY_BODY];
    ASM_MESON_TAC[SOURCE_DEPTH_EQUALITY_BODY];
    ASM_MESON_TAC[REWRITE_RULE[SOURCE_UNARY_SHIFT] SOURCE_DEPTH_INFER_ONLY]]);;
let SOURCE_STRUCTURAL_CORE = prove
 (`!env mode. source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env ==>
   source_callsShift env(source_core mode) /\ source_callsFrames env(source_core mode)`,
  REWRITE_TAC[SOURCE_CORE] THEN MESON_TAC[SOURCE_STRUCTURAL_KNOT_FRAMES;SOURCE_STRUCTURAL_KNOT_SHIFT]);;
let source_structural_knot_theorems=[
 "SOURCE_STRUCTURAL_KNOT_FRAMES",SOURCE_STRUCTURAL_KNOT_FRAMES;
 "SOURCE_STRUCTURAL_KNOT_SHIFT",SOURCE_STRUCTURAL_KNOT_SHIFT;
 "SOURCE_STRUCTURAL_CORE",SOURCE_STRUCTURAL_CORE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE STRUCTURAL KNOT VERIFIED] %s\n%!" name)source_structural_knot_theorems;;
