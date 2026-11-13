(* Projection congruence uses the proof-point law derived from the primitive
   projections, without strengthening the set-theory interface. *)
open Con_leche;;
open Source_syntax;;
open Spine_model;;
open Graded_context;;
open Source_context;;
open Source_claims;;
open Source_full;;
open Source_defeq;;
let SOURCE_FRAME_PROJ = prove
 (`!d sn i e. source_frame d (EProj sn i e) <=> source_frame d e`,
  REWRITE_TAC[SOURCE_FRAME; SOURCE_WSCOPED; SOURCE_BVARBOUND; SOURCE_LEAVES_BOUNDED; SOURCE_FVARLEAVES]);;
let SOURCE_READ_PROJ = prove
 (`!d sn i e. source_readAt d (EProj sn i e) = EProj sn i (source_readAt d e)`,
  REWRITE_TAC[SOURCE_READ_AT; SOURCE_CLOSEN]);;
let SOURCE_CTX_PROJ = prove
 (`!S cval env phi d Gamma sn i e. source_ctxOkS S cval env phi d Gamma (EProj sn i e) <=> source_ctxOkS S cval env phi d Gamma e`,
  REWRITE_TAC[SOURCE_CTXOKS; SOURCE_FVARLEAVES]);;
let SOURCE_LEAVES_GR_PROJ = prove
 (`!S cval env phi d sn i e rho. source_leavesGr S cval env phi d (EProj sn i e) rho <=> source_leavesGr S cval env phi d e rho`,
  REWRITE_TAC[SOURCE_LEAVESGR; SOURCE_FVARLEAVES]);;
let SOURCE_LEAVES_SUB_PROJ = prove
 (`!sn i e e'. source_leavesSub (EProj sn i e') (EProj sn i e) <=> source_leavesSub e' e`,
  REWRITE_TAC[SOURCE_LEAVES_SUB; SOURCE_FVARLEAVES]);;
let SOURCE_FIELD_POINT = prove
 (`!S i. SetTheory S ==> st_field S (SUC i) (st_pt S) = st_pt S`,
  SIMP_TAC[ST_FIELD_PROJ; ST_PROJ_PT]);;
let SOURCE_FIELD_NONPOINT = prove
 (`!S i v. SetTheory S /\ ~(st_field S (SUC i) v = st_pt S) ==> ~(v = st_pt S)`,
  MESON_TAC[SOURCE_FIELD_POINT]);;
let SOURCE_RED_PROJECTION = prove
 (`!S cval env phi d sn i e e'. SetTheory S /\ source_redClaim S cval env phi d e e' ==>
    source_redClaim S cval env phi d (EProj sn i e) (EProj sn i e')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RED_CLAIM; SOURCE_FRAME_PROJ; SOURCE_LEAVES_SUB_PROJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d e' /\ source_leavesSub e' e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CTX_PROJ; SOURCE_LEAVES_GR_PROJ; SOURCE_READ_PROJ; GradedDenoted; interp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env (source_readAt d e') phi rho /\
    interp S cval env (source_readAt d e) phi rho = interp S cval env (source_readAt d e') phi rho` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_RED_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_FIELD_NONPOINT]; ASM_MESON_TAC[]]);;
let SOURCE_DEFEQ_PROJECTION = prove
 (`!S cval env phi d sn sn' i e e'. SetTheory S /\ source_defeqClaim S cval env phi d e e' ==>
    source_defeqClaim S cval env phi d (EProj sn i e) (EProj sn' i e')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_DEFEQ_CLAIM; SOURCE_FRAME_PROJ; SOURCE_CTX_PROJ;
    SOURCE_LEAVES_GR_PROJ; SOURCE_READ_PROJ; GradedDenoted; interp] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `interp S cval env (source_readAt d e) phi rho = interp S cval env (source_readAt d e') phi rho` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_DEFEQ_AT THEN EXISTS_TAC `Gamma:kexpr list` THEN ASM_MESON_TAC[SOURCE_FIELD_NONPOINT]; REFL_TAC]);;
let source_projection_theorems = [
 "SOURCE_FRAME_PROJ",SOURCE_FRAME_PROJ;
 "SOURCE_READ_PROJ",SOURCE_READ_PROJ;
 "SOURCE_CTX_PROJ",SOURCE_CTX_PROJ;
 "SOURCE_LEAVES_GR_PROJ",SOURCE_LEAVES_GR_PROJ;
 "SOURCE_LEAVES_SUB_PROJ",SOURCE_LEAVES_SUB_PROJ;
 "SOURCE_FIELD_POINT",SOURCE_FIELD_POINT;
 "SOURCE_FIELD_NONPOINT",SOURCE_FIELD_NONPOINT;
 "SOURCE_RED_PROJECTION",SOURCE_RED_PROJECTION;
 "SOURCE_DEFEQ_PROJECTION",SOURCE_DEFEQ_PROJECTION];;
let () = List.iter (fun (name,th) -> if hyp th <> [] then failwith ("Open hypotheses in " ^ name);
 Printf.printf "[SOURCE PROJECTION VERIFIED] %s\n%!" name) source_projection_theorems;;
