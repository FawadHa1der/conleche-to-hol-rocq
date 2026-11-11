(* Reading the actual normalized constructor telescope yields the exact
   dependent field list and return expression used by its semantic carrier. *)
open Con_leche;;
open Source_syntax;;
open Source_frame;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_field_frames;;
let SOURCE_CLOSE_TELESCOPE_FRAME = prove
 (`!fs d body. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body ==>
   source_frame d(source_closeTelescope fs d body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES;SOURCE_CLOSE_TELESCOPE;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FRAME_INFERRED_PI THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let SOURCE_READ_ABSTRACT_PI = prove
 (`!d A body. source_fvarRange body<=SUC d ==>
   source_readAt d(EForall A(source_abstract1 d 0 body))=
    EForall(source_readAt d A)(source_readAt(SUC d)body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_CLOSE_ABSTRACT]);;
let SOURCE_READ_CLOSE_TELESCOPE = prove
 (`!fs d body. source_rawFieldFrames d fs /\ source_frame(d+LENGTH fs)body ==>
   source_readAt d(source_closeTelescope fs d body)=
    source_mkPis(source_readFields d fs)(source_readAt(d+LENGTH fs)body)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_CLOSE_TELESCOPE;SOURCE_READ_FIELDS;SOURCE_MK_PIS;LENGTH;ADD_CLAUSES] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_RAW_FIELD_FRAMES] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame(SUC d)(source_closeTelescope(t:kexpr list)(SUC d)body)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSE_TELESCOPE_FRAME THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_fvarRange(source_closeTelescope(t:kexpr list)(SUC d)body)<=SUC d` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME;SOURCE_WSCOPED_RANGE];ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_READ_ABSTRACT_PI] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`SUC d`;`body:kexpr`]) THEN ASM_REWRITE_TAC[ADD_CLAUSES]);;
let source_telescope_read_theorems = [
 "SOURCE_CLOSE_TELESCOPE_FRAME",SOURCE_CLOSE_TELESCOPE_FRAME;
 "SOURCE_READ_ABSTRACT_PI",SOURCE_READ_ABSTRACT_PI;
 "SOURCE_READ_CLOSE_TELESCOPE",SOURCE_READ_CLOSE_TELESCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TELESCOPE READ VERIFIED] %s\n%!" name)source_telescope_read_theorems;;
