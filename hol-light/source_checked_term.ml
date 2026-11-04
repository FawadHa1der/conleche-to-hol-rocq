(* Actual inference and type comparison realize an open checked term.
   Context and target typing conditions are retained for later construction. *)
open Con_leche;;
open Spine_model;;
open Source_claims;;
open Source_full;;
open Source_defeq;;
open Source_iota_fit;;
open Source_type_head;;
let SOURCE_CHECKED_TERM = prove
 (`!S cval env phi d Gamma rho e ty target. SetTheory S /\ source_fullClaim S cval env phi d e ty /\
   source_defeqClaim S cval env phi d ty target /\ source_iotaGood S cval env phi d Gamma rho e /\
   source_iotaGood S cval env phi d Gamma rho target /\ GSat S cval env Gamma phi rho /\
   source_gradedTy S cval env phi rho(source_readAt d target) ==>
   GradedDenoted S cval env(source_readAt d e)phi rho /\
   st_mem S (interp S cval env(source_readAt d e)phi rho)(interp S cval env(source_readAt d target)phi rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_iotaGood S cval env phi d Gamma rho ty /\ source_gradedTy S cval env phi rho(source_readAt d ty) /\
    st_mem S (interp S cval env(source_readAt d e)phi rho)(interp S cval env(source_readAt d ty)phi rho)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READER_FULL_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d e)phi rho` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_AT; SOURCE_IOTA_GOOD]; ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d ty)phi rho=interp S cval env(source_readAt d target)phi rho` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_IOTA_GOOD; SOURCE_GRADEDTY]) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ST_ISTY_NE_PT];
    ASM_MESON_TAC[]]);;
let source_checked_term_theorems = ["SOURCE_CHECKED_TERM",SOURCE_CHECKED_TERM];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE CHECKED TERM VERIFIED] %s\n%!" name) source_checked_term_theorems;;
