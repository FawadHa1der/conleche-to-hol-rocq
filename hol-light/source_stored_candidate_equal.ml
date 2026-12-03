(* Only actual member coordinates are read by the installed hole frame.
   Candidate functions may differ outside the stored member interval. *)
open Con_leche;;
open Source_member_holes;;
open Source_stored_lfp_data;;
open Source_ctor_access;;
let SOURCE_LFP_FRAME_CANDIDATE_EQUAL = prove
 (`!S D phi params X Y. (!m. m<source_lfpMembers D ==> X m=Y m) ==>
   source_lfpFrame S D phi params X=source_lfpFrame S D phi params Y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_FRAME] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[SOURCE_MEMBER_HOLES;LIST_EQ;LENGTH_LIST_OF_SEQ] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ]);;
let SOURCE_LFP_FIT_CANDIDATE_EQUAL = prove
 (`!S D phi params X Y m idx j xs. (!i. i<source_lfpMembers D ==> X i=Y i) ==>
   (source_lfpFit S D phi params X m idx j xs <=> source_lfpFit S D phi params Y m idx j xs)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_lfpFrame S D phi params X=source_lfpFrame S D phi params Y` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FRAME_CANDIDATE_EQUAL THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SOURCE_LFP_FIT;SOURCE_CTOR_FITS_AT;ASSUME `source_lfpFrame S D phi params X=source_lfpFrame S D phi params Y`]]);;
let source_stored_candidate_equal_theorems=[
 "SOURCE_LFP_FRAME_CANDIDATE_EQUAL",SOURCE_LFP_FRAME_CANDIDATE_EQUAL;
 "SOURCE_LFP_FIT_CANDIDATE_EQUAL",SOURCE_LFP_FIT_CANDIDATE_EQUAL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED CANDIDATE EQUAL VERIFIED] %s\n%!" name)source_stored_candidate_equal_theorems;;
