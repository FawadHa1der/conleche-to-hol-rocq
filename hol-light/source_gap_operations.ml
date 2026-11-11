(* Source binder operations preserve absence of annotated free variables. *)
open Con_leche;;
open Source_depth_gap;;
let SOURCE_GAP_INSTANTIATE = prove
 (`!e p v k. source_depthGap p e /\ source_depthGap p v ==> source_depthGap p(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_DEPTH_GAP] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_GAP]) THEN ASM_MESON_TAC[]);;
let SOURCE_GAP_ABSTRACT = prove
 (`!e p d k. source_depthGap p e ==> source_depthGap p(source_abstract1 d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_ABSTRACT1;SOURCE_DEPTH_GAP] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_GAP]) THEN ASM_MESON_TAC[]);;
let SOURCE_GAP_OPEN = prove
 (`!p d A B. p<d /\ source_depthGap p(EForall A B) ==>
   source_depthGap p(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_DEPTH_GAP] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GAP_INSTANTIATE THEN ASM_REWRITE_TAC[SOURCE_DEPTH_GAP] THEN ASM_MESON_TAC[LT_REFL]);;
let SOURCE_STRUCTURAL_WHNF_FRAMES = prove
 (`!r env. source_callsFrames env r ==> source_whnfFrames r env`,
  REWRITE_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES;SOURCE_WHNF_FRAMES] THEN MESON_TAC[]);;
let source_gap_operations_theorems=[
 "SOURCE_GAP_INSTANTIATE",SOURCE_GAP_INSTANTIATE;
 "SOURCE_GAP_ABSTRACT",SOURCE_GAP_ABSTRACT;
 "SOURCE_GAP_OPEN",SOURCE_GAP_OPEN;
 "SOURCE_STRUCTURAL_WHNF_FRAMES",SOURCE_STRUCTURAL_WHNF_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE GAP OPERATIONS VERIFIED] %s\n%!" name)source_gap_operations_theorems;;
