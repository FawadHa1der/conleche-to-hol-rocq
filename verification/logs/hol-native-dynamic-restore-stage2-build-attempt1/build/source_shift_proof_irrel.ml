(* The exact infer-only proof-irrelevance queries preserve their evaluation
   order and universe-error behavior under annotated depth shifting. *)
open Con_leche;;
open Source_proof_irrel;;
open Source_certificates;;
open Source_shift_calls;;
open Source_shift_prop_reader;;
let SOURCE_DEPTH_PROOF_IRREL_RIGHT = prove
 (`!env r p d b okA. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d b ==>
   source_proofIrrelRight r env(SUC d)(source_depthShift p b)okA=source_proofIrrelRight r env d b okA`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROOF_IRREL_RIGHT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tb` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `ttb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d ttb` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `sb:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  STRUCT_CASES_TAC(ISPEC `sb:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;
let SOURCE_DEPTH_PROOF_IRREL = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_proofIrrel r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_proofIrrel r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROOF_IRREL_SPLIT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `ta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d ta` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `tta:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `source_frame d tta` ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CALLS_FRAMES;SOURCE_UNARY_FRAMES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];ALL_TAC] THEN
  X_GEN_TAC `sa:kexpr` THEN DISCH_TAC THEN BETA_TAC THEN
  STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  ASM_SIMP_TAC[SOURCE_DEPTH_PROOF_IRREL_RIGHT]);;
let SOURCE_DEPTH_PROP_IRREL = prove
 (`!env r p d a b. source_callsShift env r /\ source_callsFrames env r /\ p<=d /\ source_frame d a /\ source_frame d b ==>
   source_propIrrel r env(SUC d)(source_depthShift p a)(source_depthShift p b)=source_propIrrel r env d a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROP_IRREL;SOURCE_DEPTH_FAST_PROOF_QUERIES] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC SOURCE_DEPTH_PROOF_IRREL THEN ASM_REWRITE_TAC[]);;
let source_shift_proof_irrel_theorems = [
 "SOURCE_DEPTH_PROOF_IRREL_RIGHT",SOURCE_DEPTH_PROOF_IRREL_RIGHT;
 "SOURCE_DEPTH_PROOF_IRREL",SOURCE_DEPTH_PROOF_IRREL;
 "SOURCE_DEPTH_PROP_IRREL",SOURCE_DEPTH_PROP_IRREL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT PROOF IRREL VERIFIED] %s\n%!" name)source_shift_proof_irrel_theorems;;
