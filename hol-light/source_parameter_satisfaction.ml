(* Accepted closed parameter telescopes supply their exact semantic
   source context and the graded type of the remaining telescope. *)
open Con_leche;;
open Source_context;;
open Source_block_shape;;
open Source_variable_context;;
open Source_parameter_context;;
open Source_telescope_context;;
let SOURCE_OPENED_PARAMETERS_GSAT = prove
 (`!n cty vars tail fs rest S cval env phi rho values.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\ GradedDenoted S cval env cty phi rho /\
   source_openPisAtFvars n cty 0=SOME(vars,tail) /\ source_stripPis n cty=SOME(fs,rest) /\
   source_spineFit S cval env phi rho fs values ==>
   GSat S cval env(source_variableContext vars)phi(source_consValues values rho)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readFields 0(MAP source_fvarTypeD vars)=fs` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_PARAMETER_CONTEXT];ALL_TAC] THEN
  SUBGOAL_THEN `source_goodFields S cval env phi rho fs` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_FIELDS THEN EXISTS_TAC `rest:kexpr` THEN
    ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD];ALL_TAC] THEN
  MP_TAC(SPECL[`fs:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`;
     `[]:kexpr list`;`values:V list`] SOURCE_GSAT_TELESCOPE) THEN
  ASM_REWRITE_TAC[GSat;APPEND_NIL;SOURCE_VARIABLE_CONTEXT]);;
let SOURCE_OPENED_PARAMETER_RESULT = prove
 (`!n cty vars tail fs rest S cval env phi rho values.
   source_fvarRange cty=0 /\ source_bvarBound cty=0 /\ source_gradedTy S cval env phi rho cty /\
   source_openPisAtFvars n cty 0=SOME(vars,tail) /\ source_stripPis n cty=SOME(fs,rest) /\
   source_spineFit S cval env phi rho fs values ==>
   source_gradedTy S cval env phi(source_consValues values rho)(source_readAt n tail)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt n tail=rest` SUBST1_TAC THENL [ASM_MESON_TAC[SOURCE_PARAMETER_CONTEXT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `fs:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD]);;
let source_parameter_satisfaction_theorems = [
 "SOURCE_OPENED_PARAMETERS_GSAT",SOURCE_OPENED_PARAMETERS_GSAT;
 "SOURCE_OPENED_PARAMETER_RESULT",SOURCE_OPENED_PARAMETER_RESULT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER SATISFACTION VERIFIED] %s\n%!" name)source_parameter_satisfaction_theorems;;
