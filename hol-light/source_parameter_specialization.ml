(* Closing the exact parameter specialization recovers the raw remaining
   telescope. Actual annotations and canonical placeholders agree by erasure. *)
open Con_leche;;
open Source_syntax;;
open Source_block_telescope;;
open Source_nest_syntax;;
open Source_open_bindings;;
open Source_canonical_parameters;;
open Source_parameter_context;;
open Source_telescope_context;;
let SOURCE_OPEN_PIS_SPECIALIZE = prove
 (`!n e d vars tail. source_openPisAtFvars n e d=SOME(vars,tail) ==>
   source_instPisWith vars e=SOME tail`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    MESON_TAC[SOURCE_INST_PIS_WITH];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;distinctness "option";SOURCE_OPTION_MAP_SOME;PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:kexpr list#kexpr` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `vars=CONS(EFVar d a0)(FST(q:kexpr list#kexpr))` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH] THEN ASM_MESON_TAC[PAIR]);;
let SOURCE_SPECIALIZED_PARAMETER_READING = prove
 (`!vars cty ty n opened tail fs rest.
   source_boundVariables vars /\ LENGTH vars=n /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars n cty 0=SOME(opened,tail) /\ source_stripPis n cty=SOME(fs,rest) /\
   source_instPisWith vars cty=SOME ty ==> source_readAt n ty=rest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_boundVariables opened /\ LENGTH(opened:kexpr list)=n /\ source_instPisWith opened cty=SOME tail`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_OPEN_BINDINGS;SOURCE_OPEN_PIS_LENGTH;SOURCE_OPEN_PIS_SPECIALIZE];ALL_TAC] THEN
  MP_TAC(SPECL[`vars:kexpr list`;`cty:kexpr`;`ty:kexpr`] SOURCE_CANONICAL_SPECIALIZED) THEN
  MP_TAC(SPECL[`opened:kexpr list`;`cty:kexpr`;`tail:kexpr`] SOURCE_CANONICAL_SPECIALIZED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_eraseFVarTys ty=source_eraseFVarTys tail` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_PARAMETER_CONTEXT]);;
let SOURCE_SPECIALIZED_PARAMETER_TYPE = prove
 (`!vars cty ty n opened tail fs rest S cval env phi rho values.
   source_boundVariables vars /\ LENGTH vars=n /\ source_fvarRange cty=0 /\ source_bvarBound cty=0 /\
   source_openPisAtFvars n cty 0=SOME(opened,tail) /\ source_stripPis n cty=SOME(fs,rest) /\
   source_instPisWith vars cty=SOME ty /\ source_gradedTy S cval env phi rho cty /\
   source_spineFit S cval env phi rho fs values ==>
   source_gradedTy S cval env phi(source_consValues values rho)(source_readAt n ty)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt n ty=rest` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPECIALIZED_PARAMETER_READING];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GRADED_TELESCOPE_TAIL THEN EXISTS_TAC `fs:kexpr list` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_STRIP_PIS_REBUILD]);;
let source_parameter_specialization_theorems = [
 "SOURCE_OPEN_PIS_SPECIALIZE",SOURCE_OPEN_PIS_SPECIALIZE;
 "SOURCE_SPECIALIZED_PARAMETER_READING",SOURCE_SPECIALIZED_PARAMETER_READING;
 "SOURCE_SPECIALIZED_PARAMETER_TYPE",SOURCE_SPECIALIZED_PARAMETER_TYPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE PARAMETER SPECIALIZATION VERIFIED] %s\n%!" name)source_parameter_specialization_theorems;;
