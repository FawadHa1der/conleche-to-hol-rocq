(* Actual basis installation preserves every stored companion and adds
   the exact native Eq package only in its own basis branch. *)
open Con_leche;;
open Source_container_static_state;;
open Source_basis_container_state;;
open Source_native_eq_basis_static;;
open Source_history_basis_records;;
let SOURCE_LFP_CONTAINER_STATIC_BASIS = prove
 (`!kind S cval env out blocks. SetTheory S /\
   source_lfpContainerStaticState S cval env blocks /\ source_checkBasis env kind=INR out ==>
   source_lfpContainerStaticState S(source_basisReading kind S cval)out
    (source_basisContainerData kind S cval env blocks)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_retainedNames cval env(source_basisReading kind S cval)out` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BASIS_RETAINED_NAMES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpContainerStaticState S(source_basisReading kind S cval)out blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `kind=BasisEq`]) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]
    SOURCE_NATIVE_EQ_BASIS_STATIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_APPEND THEN ASM_REWRITE_TAC[]);;
let source_basis_container_static_theorems=[
 "SOURCE_LFP_CONTAINER_STATIC_BASIS",SOURCE_LFP_CONTAINER_STATIC_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BASIS CONTAINER STATIC VERIFIED] %s\n%!" name)source_basis_container_static_theorems;;
