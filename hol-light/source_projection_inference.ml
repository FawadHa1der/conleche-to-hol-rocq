(* Both actual projection inference lanes follow from static field-table
   scopes and value laws. Infer-only transport uses actual Pi rigidity. *)
open Con_leche;;
open Spine_model;;
open Graded_context;;
open Graded_kernel;;
open Io_grade;;
open Source_syntax;;
open Source_context;;
open Source_claims;;
open Source_io;;
open Source_full;;
open Source_projection;;
open Source_projection_run;;
open Source_projection_frames;;
open Source_projection_types;;
open Source_projection_typed;;
let SOURCE_LEAVES_TO_PROJ = prove
 (`!out sn i e. source_leavesSub out(EProj sn i e) <=> source_leavesSub out e`,
  REWRITE_TAC[SOURCE_LEAVES_SUB;SOURCE_FVARLEAVES]);;
let SOURCE_PROJECTION_FULL = prove
 (`!S cval env phi d sn i e ty ty' out. source_projectionScoped env /\ source_projectionTypes S cval env /\
   source_inferProjection env sn i e ty'=INR out /\ source_fullClaim S cval env phi d e ty /\
   source_redClaim S cval env phi d ty ty' ==> source_fullClaim S cval env phi d(EProj sn i e)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_FULL_CLAIM;SOURCE_FRAME_PROJ;SOURCE_LEAVES_TO_PROJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_CLAIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty' /\ source_leavesSub ty' e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_LEAVES_SUB_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d out /\ source_leavesSub out e` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_FRAMES THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`sn:kname`;`i:num`;`ty':kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTX_PROJ;SOURCE_LEAVES_GR_PROJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d e)phi rho /\
    GIOMem S cval env phi(source_readAt d ty)rho(interp S cval env(source_readAt d e)phi rho)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
      `e:kexpr`;`ty:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_FULL_AT) THEN
    ASM_REWRITE_TAC[GIOMem;SOURCE_GRADEDTY] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `GIOMem S cval env phi(source_readAt d ty')rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLAIM_MEM_RED THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB];ALL_TAC] THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `sn:kname`;`i:num`;`e:kexpr`;`ty':kexpr`;`out:kexpr`;`rho:num->V`]SOURCE_PROJECTION_TYPED) THEN
  ASM_REWRITE_TAC[GIOMem;SOURCE_GRADEDTY] THEN MESON_TAC[]);;
let SOURCE_PROJECTION_READ_NOT_PI = prove
 (`!env sn i e ty out d A B. source_inferProjection env sn i e ty=INR out ==>
   ~(source_readAt d ty=EForall A B)`,
  MESON_TAC[SOURCE_READ_PI_SHAPE;SOURCE_PROJECTION_NOT_PI]);;
let SOURCE_PROJECTION_IO = prove
 (`!S cval env phi d sn i e ty ty' out. SetTheory S /\ source_projectionScoped env /\ source_projectionTypes S cval env /\
   source_inferProjection env sn i e ty'=INR out /\ source_ioClaim S cval env phi d e ty /\
   source_redClaim S cval env phi d ty ty' /\ (!A B. ty=EForall A B ==> ty'=ty) ==>
   source_ioClaim S cval env phi d(EProj sn i e)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_IO_CLAIM;SOURCE_FRAME_PROJ;SOURCE_LEAVES_TO_PROJ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_frame d ty /\ source_leavesSub ty e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_IO_CLAIM];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty' /\ source_leavesSub ty' e` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RED_CLAIM;SOURCE_LEAVES_SUB_TRANS];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d out /\ source_leavesSub out e` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PROJECTION_FRAMES THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`sn:kname`;`i:num`;`ty':kexpr`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CTX_PROJ;SOURCE_LEAVES_GR_PROJ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `interp S cval env(source_readAt d(EProj sn i e))phi rho=st_pt S` THENL
   [ASM_REWRITE_TAC[SOURCE_IO_POINT];ALL_TAC] THEN
  SUBGOAL_THEN `~(interp S cval env(source_readAt d e)phi rho=st_pt S)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIELD_NONPOINT THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(interp S cval env(source_readAt d(EProj sn i e))phi rho=st_pt S)` THEN
    REWRITE_TAC[SOURCE_READ_PROJ;interp];ALL_TAC] THEN
  SUBGOAL_THEN `GradedDenoted S cval env(source_readAt d e)phi rho` ASSUME_TAC THENL
   [UNDISCH_TAC `GradedDenoted S cval env(source_readAt d(EProj sn i e))phi rho` THEN REWRITE_TAC[SOURCE_READ_PROJ;GradedDenoted] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORel S cval env phi d ty rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
      `e:kexpr`;`ty:kexpr`;`Gamma:kexpr list`;`rho:num->V`]SOURCE_IO_AT) THEN
    ASM_REWRITE_TAC[SOURCE_OPEN_IORELN] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_openIORel S cval env phi d ty' rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLAIM_REL_RED THEN MAP_EVERY EXISTS_TAC[`ty:kexpr`;`Gamma:kexpr list`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CTX_SUB;SOURCE_LEAVES_GR_SUB];ALL_TAC] THEN
  SUBGOAL_THEN `GIOMem S cval env phi(source_readAt d ty')rho(interp S cval env(source_readAt d e)phi rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
      `source_readAt d ty'`;`rho:num->V`;`interp S cval env(source_readAt d e)phi rho`]GIO_REL_NON_PI) THEN
    ASM_REWRITE_TAC[GSYM SOURCE_OPEN_IOREL] THEN ASM_MESON_TAC[SOURCE_PROJECTION_READ_NOT_PI];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_IO_OF_MEMBER THEN
  MP_TAC(ISPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`d:num`;
    `sn:kname`;`i:num`;`e:kexpr`;`ty':kexpr`;`out:kexpr`;`rho:num->V`]SOURCE_PROJECTION_TYPED) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_projection_inference_theorems = [
 "SOURCE_LEAVES_TO_PROJ",SOURCE_LEAVES_TO_PROJ;
 "SOURCE_PROJECTION_FULL",SOURCE_PROJECTION_FULL;
 "SOURCE_PROJECTION_READ_NOT_PI",SOURCE_PROJECTION_READ_NOT_PI;
 "SOURCE_PROJECTION_IO",SOURCE_PROJECTION_IO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PROJECTION INFERENCE VERIFIED] %s\n%!" name)source_projection_inference_theorems;;
