(* Full history-state preservation for the exact basis, quotient and
   recognized primitive inductive branches of the actual checker. *)
open Con_leche;;
open Source_inductive_stage;;
open Source_quotient_stage;;


open Source_history_basis_records;;
open Source_history_basis_static;;
open Source_history_static_state;;
open Source_history_state;;
open Source_recursor_history_services;;
open Source_full_dispatch;;
open Source_builtin_state_axioms;;
let SOURCE_HISTORY_STATE_BASIS = prove
 (`!kind S cval env out. SetTheory S /\ source_historyState S cval env /\ source_checkBasis env kind=INR out ==>
   source_historyState S(source_basisReading kind S cval)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_HISTORY_FROM_STATIC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_HISTORY_STATIC_BASIS THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_HISTORY_STATIC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_RUNTIME_IOTA_SHAPE_BASIS THEN EXISTS_TAC `kind:basis_kind` THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_HISTORY_STATE];
    MATCH_MP_TAC SOURCE_RECURSOR_HISTORY_BASIS THEN EXISTS_TAC `env:kenv` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_HISTORY_STATE]]);;
let SOURCE_HISTORY_STATE_QUOTIENT = prove
 (`!S cval env kind cv out. SetTheory S /\ source_historyState S cval env /\ source_checkQuotient env kind cv=INR out ==>
   source_historyState S(source_quotientReading kind S cval)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN;SOURCE_QUOTIENT_READING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_HISTORY_STATE_BASIS]);;
let SOURCE_HISTORY_STATE_PINNED_INDUCTIVE = prove
 (`!S cval env kind checkBlock r block np out. SetTheory S /\ source_historyState S cval env /\ source_basisPinHit block=SOME kind /\
   source_checkInductiveWith checkBlock r env block np=INR out ==>
   source_historyState S(source_basisReading kind S cval)out`,
  MESON_TAC[SOURCE_INDUCTIVE_BASIS_FIRST;SOURCE_HISTORY_STATE_BASIS]);;
let source_history_basis_state_theorems=["SOURCE_HISTORY_STATE_BASIS",SOURCE_HISTORY_STATE_BASIS;
"SOURCE_HISTORY_STATE_QUOTIENT",SOURCE_HISTORY_STATE_QUOTIENT;
"SOURCE_HISTORY_STATE_PINNED_INDUCTIVE",SOURCE_HISTORY_STATE_PINNED_INDUCTIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY BASIS VERIFIED] %s\n%!" name)source_history_basis_state_theorems;;
