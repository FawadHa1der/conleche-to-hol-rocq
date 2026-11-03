(* The case-3 full certificate grades every constructor argument, including
   arguments not available as graded subterms of a proposition-valued major. *)
open Con_leche;;
open Source_syntax;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Source_claims;;
open Source_full;;
open Source_defeq;;
open Source_inference;;
open Source_iota;;
let SOURCE_CERTIFIED_INFERRED_ARGS = prove
 (`!args r env d ty. source_certifiedSpine args r env d ty ==>
    ALL (\a. ?ta. source_call_infer r env d a = INR ta) args`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN ASM_REWRITE_TAC[SOURCE_CERTIFIED_SPINE; ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_IOTA_ALL_FULL_CALLS = prove
 (`!args r env d ty. source_iotaCertsFull args r env d ty = INR T ==>
    ALL (\a. ?ta. source_call_infer r env d a = INR ta) args`,
  REWRITE_TAC[SOURCE_IOTA_CERTS_FULL_SUCCESS] THEN MESON_TAC[SOURCE_CERTIFIED_INFERRED_ARGS]);;
let SOURCE_IOTA_CERTS_GRADE = prove
 (`!S cval r env phi d ty args Gamma rho.
    (!a ta. source_call_infer r env d a = INR ta ==> source_fullClaim S cval env phi d a ta) /\
    ALL (source_frame d) args /\ ALL (source_ctxOkS S cval env phi d Gamma) args /\
    ALL (\a. source_leavesGr S cval env phi d a rho) args /\ GSat S cval env Gamma phi rho /\
    source_iotaCertsFull args r env d ty = INR T ==>
    ALL (\a. GradedDenoted S cval env (source_readAt d a) phi rho) args`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\a. ?ta. source_call_infer r env d a = INR ta) args` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_IOTA_ALL_FULL_CALLS THEN EXISTS_TAC `ty:kexpr` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_TAC THEN X_GEN_TAC `a:kexpr` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?ta. source_call_infer r env d a = INR ta` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a:kexpr`; `ta:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) THEN ASM_MESON_TAC[ALL_MEM]);;
let SOURCE_IOTA_ARGUMENT_TYPED = prove
 (`!S cval env phi d a ta A Gamma rho. source_fullClaim S cval env phi d a ta /\ source_defeqClaim S cval env phi d ta A /\
    source_frame d a /\ source_frame d A /\ source_ctxOkS S cval env phi d Gamma a /\ source_ctxOkS S cval env phi d Gamma A /\
    GSat S cval env Gamma phi rho /\ source_leavesGr S cval env phi d a rho /\ source_leavesGr S cval env phi d A rho /\
    source_gradedTy S cval env phi rho (source_readAt d A) ==>
    GradedDenoted S cval env (source_readAt d a) phi rho /\
    st_mem S (interp S cval env (source_readAt d a) phi rho) (interp S cval env (source_readAt d A) phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d ta /\ source_leavesSub ta a` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FULL_CLAIM]; ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxOkS S cval env phi d Gamma ta /\ source_leavesGr S cval env phi d ta rho` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CTX_SUB; SOURCE_LEAVES_GR_SUB]; ALL_TAC] THEN
  g_use (ISPECL [`S:st_ops`; `cval:kname->(kname->num)->V`; `env:kenv`; `phi:kname->num`; `d:num`;
    `a:kexpr`; `ta:kexpr`; `Gamma:kexpr list`; `rho:num->V`] SOURCE_FULL_AT) [SOURCE_GRADEDTY] THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d ta) phi rho = interp S cval env (source_readAt d A) phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_GRADEDTY; ST_ISTY_NE_PT]; ASM_MESON_TAC[]]);;
let source_iota_certificates_theorems = [
 "SOURCE_CERTIFIED_INFERRED_ARGS",SOURCE_CERTIFIED_INFERRED_ARGS;
 "SOURCE_IOTA_ALL_FULL_CALLS",SOURCE_IOTA_ALL_FULL_CALLS;
 "SOURCE_IOTA_CERTS_GRADE",SOURCE_IOTA_CERTS_GRADE;
 "SOURCE_IOTA_ARGUMENT_TYPED",SOURCE_IOTA_ARGUMENT_TYPED];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE IOTA CERTIFICATES VERIFIED] %s\n%!" name) source_iota_certificates_theorems;;
