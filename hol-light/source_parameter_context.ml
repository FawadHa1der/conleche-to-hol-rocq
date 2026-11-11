(* The actual opened parameter annotations recover the original
   closed parameter telescope, without a supplied context identity. *)
open Con_leche;;
open Source_syntax;;
open Source_constants;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_hole_telescope;;
open Source_open_fields;;
open Source_reopened_fields;;
let SOURCE_PARAMETER_CONTEXT = prove
 (`!n cty vars tail fs rest. source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars n cty 0=SOME(vars,tail) /\ source_stripPis n cty=SOME(fs,rest) ==>
   source_readFields 0(MAP source_fvarTypeD vars)=fs /\ source_readAt n tail=rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 0 cty` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLOSED_FRAME THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`cty:kexpr`;`0`;`vars:kexpr list`;`tail:kexpr`] SOURCE_OPEN_FIELDS_READING) THEN
  ASM_SIMP_TAC[SOURCE_READ_AT;SOURCE_CLOSE_NO_FVARS;ADD_CLAUSES] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`n:num`;`cty:kexpr`;`fs:kexpr list`;`rest:kexpr`] SOURCE_STRIP_PIS_REBUILD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_MK_PIS_INJECTIVE_LENGTH THEN
  ASM_REWRITE_TAC[SOURCE_READ_FIELDS_LENGTH;LENGTH_MAP;SOURCE_READ_AT] THEN ASM_MESON_TAC[SOURCE_OPEN_PIS_LENGTH]);;
let source_parameter_context_theorems = ["SOURCE_PARAMETER_CONTEXT",SOURCE_PARAMETER_CONTEXT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER CONTEXT VERIFIED] %s\n%!" name)source_parameter_context_theorems;;
