(* The actual checked result-index syntax is hole free, even for a
   recursive field telescope. Its reading is unchanged after the same
   fitted field values are pushed over two candidate frames. *)
open Con_leche;;
open Source_hole_spines;;
open Source_nonrecursive_fields;;
open Source_recursive_candidate_frames;;
let SOURCE_CANDIDATE_FRAME_OFF = prove
 (`!S cval env phi params k ids iws X Y.
   source_agreeOff(\i. i<k)(source_candidateFrame S cval env phi params k ids iws X)
     (source_candidateFrame S cval env phi params k ids iws Y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CANDIDATE_FRAME] THEN
  MP_TAC(SPECL[`0`;`k:num`;`source_memberHoles S cval env phi params k ids iws X`;
    `source_memberHoles S cval env phi params k ids iws Y`;`params:num->V`] SOURCE_PUSHED_HOLES_AGREE) THEN
  REWRITE_TAC[SOURCE_MEMBER_HOLES_LENGTH;SOURCE_CLOSED_HOLES_PREFIX]);;
let SOURCE_RECURSIVE_RESULT_READING = prove
 (`!S cval env phi params k ids iws X Y fs es xs iw.
   ALL(source_noHoles(source_afterHoles(\i. i<k)fs))es /\
   source_spineFit S cval env phi(source_candidateFrame S cval env phi params k ids iws X)fs xs ==>
   source_indexValue S cval env phi iw
    (source_consValues xs(source_candidateFrame S cval env phi params k ids iws X))es=
   source_indexValue S cval env phi iw
    (source_consValues xs(source_candidateFrame S cval env phi params k ids iws Y))es`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_INDEX_VALUE] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SOURCE_CONST_MAP_READING THEN
  EXISTS_TAC `source_underTele S cval env phi(source_agreeOff(\i. i<k))fs` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL_NO_HOLES_CONST THEN
    EXISTS_TAC `source_afterHoles(\i. i<k)fs` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_AGREES_OFF_TELE THEN REWRITE_TAC[SOURCE_AGREES_OFF];
    MATCH_MP_TAC SOURCE_UNDER_TELE_VALUES THEN ASM_REWRITE_TAC[SOURCE_CANDIDATE_FRAME_OFF]]);;
let source_recursive_result_reading_theorems = [
 "SOURCE_CANDIDATE_FRAME_OFF",SOURCE_CANDIDATE_FRAME_OFF;
 "SOURCE_RECURSIVE_RESULT_READING",SOURCE_RECURSIVE_RESULT_READING];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE RESULT READING VERIFIED] %s\n%!" name)source_recursive_result_reading_theorems;;
