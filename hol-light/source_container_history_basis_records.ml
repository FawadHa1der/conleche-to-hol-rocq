(* Basis packages preserve arbitrary existing generated construction records. *)
open Con_leche;;
open Source_basis_stage;;
open Source_basis_grading;;

open Source_container_history_retained_entry;;
open Source_container_recursor_history;;
open Source_basis_heads;;
open Source_basis_native;;
open Source_basis_recursors;;
open Source_resolution_reading;;
open Source_declaration_checks;;
open Source_history_basis_records;;
let SOURCE_CONTAINER_RECURSOR_HISTORY_BASIS = prove
 (`!kind S cval env out. SetTheory S /\ source_containerRecursorHistoryState S cval env /\
   source_checkBasis env kind=INR out ==>
   source_containerRecursorHistoryState S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CONTAINER_RECURSOR_HISTORY_STATE] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM(CIRec cv mi rp rules)(source_basisDeclarations kind) \/ Env_find env c=SOME(CIRec cv mi rp rules)` DISJ_CASES_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BASIS_RUN;SOURCE_BASIS_LOOKUP];
    MP_TAC(SPECL[`kind:basis_kind`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`;
      `c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]SOURCE_BASIS_NEW_RECURSOR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    MATCH_MP_TAC SOURCE_CONTAINER_RECURSOR_HISTORY_RETAINED_ENTRY THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`;`cv:constant_val`;`mi:num`;`rp:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_BASIS_TRANSFER;MATCH_MP_TAC SOURCE_BASIS_RETAINED_NAMES] THEN FIRST_ASSUM ACCEPT_TAC]);;

let source_container_history_basis_records_theorems=[
 "SOURCE_CONTAINER_RECURSOR_HISTORY_BASIS",SOURCE_CONTAINER_RECURSOR_HISTORY_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY PRESERVATION VERIFIED] %s\n%!" name)source_container_history_basis_records_theorems;;
