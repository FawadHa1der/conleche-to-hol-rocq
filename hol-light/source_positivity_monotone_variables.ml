(* The directed field induction retains one actual annotated source
   binding list. Later named containers can therefore recover their
   checked older parameter prefix, even through normalized binders. *)
open Con_leche;;
open Source_nested_variable_types;;
open Source_variable_type_context;;
open Source_positivity_derivation_reading;;
open Source_positivity_monotone_context;;
open Source_hole_frames;;
let SOURCE_POS_VARIABLE_REDUCTION = prove
 (`!S cval env phi rel d e out.
   SetTheory S /\ source_nestedVariableTypes S cval env phi rel d e /\
   source_redClaim S cval env phi d e out ==>
   source_nestedVariableTypes S cval env phi rel d out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN STRIP_TAC THEN
  EXISTS_TAC `vars:kexpr list` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_RED]);;
let SOURCE_POS_VARIABLE_OPEN_MONO = prove
 (`!S cval env phi rel d A B.
   source_nestedVariableTypes S cval env phi rel d(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt d A) ==>
   source_nestedVariableTypes S cval env phi(source_underRel S cval env phi rel(source_readAt d A))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN STRIP_TAC THEN
  EXISTS_TAC `APPEND vars[EFVar d A]` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_UNDER_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_OPEN;SOURCE_MONO_ON;SOURCE_SUBSET_V]);;
let SOURCE_POS_VARIABLE_OPEN_NORMAL_MONO = prove
 (`!S cval env phi r ctx prog d A B kind nd ts rel.
   SetTheory S /\ source_callsSound S cval env phi r /\
   source_posDeriv r env ctx(SourcePosField prog d 0 A kind nd)ts /\
   source_nestedVariableTypes S cval env phi rel d(EForall A B) /\
   source_monoOn S cval env phi rel(source_readAt d nd) ==>
   source_nestedVariableTypes S cval env phi(source_underRel S cval env phi rel(source_readAt d nd))
    (SUC d)(source_inst1(EFVar d A)0 B)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_nestedVariableTypes S cval env phi rel d(EForall A B)` THEN
  REWRITE_TAC[SOURCE_NESTED_VARIABLE_TYPES] THEN DISCH_THEN(X_CHOOSE_THEN `vars:kexpr list` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `APPEND vars[EFVar d A]` THEN ASM_REWRITE_TAC[LENGTH_APPEND;LENGTH;ADD_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC[`sigma:num->V`;`sigma':num->V`] THEN REWRITE_TAC[SOURCE_UNDER_REL] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V`(X_CHOOSE_THEN `rho:num->V`(X_CHOOSE_THEN `rho':num->V` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_variableTypeAt S cval env phi rho vars(EForall A B) /\
   source_variableTypeAt S cval env phi rho' vars(EForall A B)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `interp S cval env(source_readAt d A)phi rho=interp S cval env(source_readAt d nd)phi rho /\
   interp S cval env(source_readAt d A)phi rho'=interp S cval env(source_readAt d nd)phi rho'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ASM_MESON_TAC[SOURCE_POS_FIELD_READING;SOURCE_VARIABLE_TYPE_DOMAIN;SOURCE_VARIABLE_TYPE_FRAMED];ALL_TAC] THEN
  CONJ_TAC THEN ASM_MESON_TAC[SOURCE_VARIABLE_TYPE_OPEN;SOURCE_MONO_ON;SOURCE_SUBSET_V]);;
let source_positivity_monotone_variables_theorems=[
 "SOURCE_POS_VARIABLE_REDUCTION",SOURCE_POS_VARIABLE_REDUCTION;
 "SOURCE_POS_VARIABLE_OPEN_MONO",SOURCE_POS_VARIABLE_OPEN_MONO;
 "SOURCE_POS_VARIABLE_OPEN_NORMAL_MONO",SOURCE_POS_VARIABLE_OPEN_NORMAL_MONO];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY MONOTONE VARIABLES VERIFIED] %s\n%!" name)source_positivity_monotone_variables_theorems;;
