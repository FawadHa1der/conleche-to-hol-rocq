(* The stored dependent field body is interpreted under the projected member
   followed by the reversed parameter values, exactly as typeAt substitutes. *)
open Con_leche;;
open Spine_model;;
open Source_syntax;;
open Source_inference;;
open Source_bulk_syntax;;
open Source_bulk_prefix;;
open Source_projection_run;;
open Source_projection_frames;;
let SOURCE_PROJECTION_BODY = new_definition
 `source_projectionBody entry us=source_instantiateLevels(source_pe_levelparams entry)us(source_pe_body entry)`;;
let SOURCE_PROJECTION_BODY_RHO = new_definition
 `source_projectionBodyRho ps major rho=source_valuePrefix(CONS major(REVERSE ps))rho`;;
let SOURCE_PROJECTION_REPLACEMENTS_CLOSED = prove
 (`!args e d. source_frame d e /\ ALL(source_frame d)args ==>
   ALL(\v. source_bvarBound v=0)(CONS e(REVERSE args))`,
  REWRITE_TAC[ALL;SOURCE_PROJECTION_REVERSE_ALL] THEN MESON_TAC[SOURCE_FRAME;ALL_MEM]);;
let SOURCE_PROJECTION_READING = prove
 (`!S cval env phi entry us args e d rho. source_fvarRange(source_pe_body entry)=0 /\
   source_frame d e /\ ALL(source_frame d)args ==>
   interp S cval env(source_readAt d(source_typeAt entry us args e))phi rho=
   interp S cval env(source_projectionBody entry us)phi
    (source_projectionBodyRho(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)
      (interp S cval env(source_readAt d e)phi rho)rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\v. source_bvarBound v=0)(CONS e(REVERSE args))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_REPLACEMENTS_CLOSED THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TYPE_AT;SOURCE_PROJECTION_BODY;SOURCE_PROJECTION_BODY_RHO] THEN
  ASM_SIMP_TAC[SOURCE_BULK_PREFIX_READING;SOURCE_LEVELS_RANGE;MAP;MAP_REVERSE]);;
let SOURCE_PROJECTION_GRADING = prove
 (`!S cval env phi entry us args e d rho. source_fvarRange(source_pe_body entry)=0 /\
   source_frame d e /\ ALL(source_frame d)args /\ GradedDenoted S cval env(source_readAt d e)phi rho /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args ==>
   (GradedDenoted S cval env(source_readAt d(source_typeAt entry us args e))phi rho <=>
    GradedDenoted S cval env(source_projectionBody entry us)phi
    (source_projectionBodyRho(MAP(\a. interp S cval env(source_readAt d a)phi rho)args)
      (interp S cval env(source_readAt d e)phi rho)rho))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\v. source_bvarBound v=0)(CONS e(REVERSE args))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_REPLACEMENTS_CLOSED THEN EXISTS_TAC `d:num` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TYPE_AT;SOURCE_PROJECTION_BODY;SOURCE_PROJECTION_BODY_RHO] THEN
  ASM_SIMP_TAC[SOURCE_BULK_PREFIX_GRADING;SOURCE_LEVELS_RANGE;SOURCE_PROJECTION_REPLACEMENTS_CLOSED;
    ALL;SOURCE_PROJECTION_REVERSE_ALL;MAP;MAP_REVERSE]);;
let source_projection_reading_theorems = [
 "SOURCE_PROJECTION_REPLACEMENTS_CLOSED",SOURCE_PROJECTION_REPLACEMENTS_CLOSED;
 "SOURCE_PROJECTION_READING",SOURCE_PROJECTION_READING;
 "SOURCE_PROJECTION_GRADING",SOURCE_PROJECTION_GRADING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION READING VERIFIED] %s\n%!" name)source_projection_reading_theorems;;
