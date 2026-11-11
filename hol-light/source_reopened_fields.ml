(* Reopening the stored normalized telescope yields exactly its closed
   normalized field readings, including changed annotation syntax. *)
open Con_leche;;
open Source_syntax;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_field_frames;;
open Source_telescope_read;;
open Source_open_fields;;
let SOURCE_MK_PIS_INJECTIVE_LENGTH = prove
 (`!fs gs body rest. LENGTH fs=LENGTH gs /\ source_mkPis fs body=source_mkPis gs rest ==>
   fs=gs /\ body=rest`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `gs:kexpr list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_MK_PIS;LENGTH;NOT_SUC;SUC_INJ;injectivity "kexpr";injectivity "list"] THEN
  ASM_MESON_TAC[]);;
let SOURCE_REOPENED_FIELDS = prove
 (`!fs d body fvs rest. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body /\
   source_openPisAtFvars(LENGTH fs)(source_closeTelescope fs d body)d=SOME(fvs,rest) ==>
   source_readFields d(MAP source_fvarTypeD fvs)=source_readFields d fs /\
   source_readAt(d+LENGTH fs)rest=source_readAt(d+LENGTH fs)body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d(source_closeTelescope fs d body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(fvs:kexpr list)=LENGTH(fs:kexpr list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH];ALL_TAC] THEN
  MP_TAC(SPECL[`LENGTH(fs:kexpr list)`;`source_closeTelescope fs d body`;`d:num`;`fvs:kexpr list`;`rest:kexpr`]
    SOURCE_OPEN_FIELDS_READING) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SOURCE_READ_CLOSE_TELESCOPE] THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_MK_PIS_INJECTIVE_LENGTH THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP] THEN ASM_MESON_TAC[]);;
let source_reopened_fields_theorems = [
 "SOURCE_MK_PIS_INJECTIVE_LENGTH",SOURCE_MK_PIS_INJECTIVE_LENGTH;
 "SOURCE_REOPENED_FIELDS",SOURCE_REOPENED_FIELDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE REOPENED FIELDS VERIFIED] %s\n%!" name)source_reopened_fields_theorems;;
