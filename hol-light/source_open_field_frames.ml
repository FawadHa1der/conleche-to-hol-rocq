(* Opening the exact source telescope supplies every successive raw domain
   frame and the final body frame used by generated minor interpretation. *)
open Con_leche;;
open Source_parameter_comparison;;
open Source_field_frames;;
let SOURCE_OPEN_FIELD_FRAMES = prove
 (`!n e d fvs body. source_frame d e /\ source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_rawFieldFrames d(MAP source_fvarTypeD fvs) /\ source_frame(d+n)body`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ;ADD_CLAUSES] THEN
    MESON_TAC[MAP;SOURCE_RAW_FIELD_FRAMES];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A /\ source_frame(SUC d)(source_inst1(EFVar d A)0 B)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS];
      MATCH_MP_TAC SOURCE_FRAME_OPEN THEN ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1(EFVar d A)0 B`;`SUC d`;`more:kexpr list`;`body:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[MAP;SOURCE_FVAR_TYPE;SOURCE_RAW_FIELD_FRAMES;ADD_CLAUSES] THEN ASM_MESON_TAC[ADD_CLAUSES]);;
let source_open_field_frames_theorems=["SOURCE_OPEN_FIELD_FRAMES",SOURCE_OPEN_FIELD_FRAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE OPEN FIELD FRAMES VERIFIED] %s\n%!" name)source_open_field_frames_theorems;;
