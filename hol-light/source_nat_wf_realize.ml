(* Compose the actual full-inference and equality claims in the concrete
   four-variable WF certificate context, then remove its two hypothesis slots. *)
open Con_leche;;
open Spine_model;;
open Source_constants;;
open Source_checked_term;;
open Source_nat_context;;
open Source_nat_wf_context;;
open Source_nat_wf_transport;;
let SOURCE_WF_REALIZE_CONTEXT = prove
 (`!S cval env phi h1 h2 target applied inferred rho v1 v2. SetTheory S /\ GradedEnvModel S env cval /\
   source_monoDecl env natName(ESort(LSucc LZero)) /\
   source_fullClaim S cval env phi 4 applied inferred /\ source_defeqClaim S cval env phi 4 inferred target /\
   source_frame 2 h1 /\ source_frame 2 h2 /\ source_frame 2 target /\ source_natLeaves target /\
   source_frame 4 applied /\ source_wfAllowed h1 h2 applied /\ GSat S cval env source_natEquationContext phi rho /\
   source_gradedTy S cval env phi rho(source_readAt 2 h1) /\ source_gradedTy S cval env phi rho(source_readAt 2 h2) /\
   st_mem S v1(interp S cval env(source_readAt 2 h1)phi rho) /\ st_mem S v2(interp S cval env(source_readAt 2 h2)phi rho) /\
   source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4 target) ==>
   st_mem S (interp S cval env(source_readAt 4 applied)phi(vpush v2(vpush v1 rho)))
     (interp S cval env(source_readAt 2 target)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GSat S cval env(source_wfContext h1 h2)phi(vpush v2(vpush v1 rho))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_CONTEXT_SAT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4 h1) /\
    source_gradedTy S cval env phi(vpush v2(vpush v1 rho))(source_readAt 4 h2)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_WF_CONTEXT_GRADES THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `source_frame 4 target /\ source_wfAllowed h1 h2 target` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SOURCE_WF_FRAME_MONO THEN EXISTS_TAC `2` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
     ASM_MESON_TAC[SOURCE_WF_ALLOWED_NAT]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`4`;
    `source_wfContext h1 h2`;`vpush v2(vpush v1 rho):num->V`;`applied:kexpr`;`inferred:kexpr`;`target:kexpr`] SOURCE_CHECKED_TERM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SOURCE_WF_CONTEXT_GOOD THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SOURCE_WF_READ_TWO_PUSH] THEN MESON_TAC[]]);;
let source_nat_wf_realize_theorems = ["SOURCE_WF_REALIZE_CONTEXT",SOURCE_WF_REALIZE_CONTEXT];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE NAT WF REALIZE VERIFIED] %s\n%!" name) source_nat_wf_realize_theorems;;
