(* The actual initialized state stores only Eq and generated container
   datums, while retaining exact native primitive history and semantics. *)
open Con_leche;;
open Source_container_history_state;;
open Source_container_history_basis_state;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_basis_container_state;;
open Source_basis_container_static;;
open Source_quotient_stage;;
open Source_inductive_stage;;
open Source_full_dispatch;;
let SOURCE_CONTAINER_HISTORY_INSTALLED_STATE = new_definition
 `source_containerHistoryInstalledState S env cval blocks <=>
   source_containerHistoryState S cval env /\
   source_lfpContainerSupportedState S env cval blocks /\
   source_lfpContainerStaticState S cval env blocks`;;
let SOURCE_CONTAINER_HISTORY_INSTALLED_EMPTY = prove
 (`!S cval. SetTheory S ==>
   source_containerHistoryInstalledState S Env_empty cval []`,
  REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE;
   SOURCE_LFP_CONTAINER_SUPPORTED_EMPTY;SOURCE_LFP_CONTAINER_STATIC_EMPTY] THEN
  MESON_TAC[SOURCE_CONTAINER_HISTORY_STATE_EMPTY]);;
let SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS = prove
 (`!kind S cval env out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\
   source_checkBasis env kind=INR out ==>
   source_containerHistoryInstalledState S out(source_basisReading kind S cval)
    (source_basisContainerData kind S cval env blocks)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CONTAINER_HISTORY_INSTALLED_STATE] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_HISTORY_STATE_BASIS THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_BASIS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_BASIS THEN ASM_REWRITE_TAC[]]);;
let SOURCE_CONTAINER_HISTORY_INSTALLED_QUOTIENT = prove
 (`!S cval env kind cv out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\
   source_checkQuotient env kind cv=INR out ==>
   source_containerHistoryInstalledState S out(source_quotientReading kind S cval)blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_QUOTIENT_RUN;SOURCE_QUOTIENT_READING] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`BasisQuot`;`S:st_ops`;`cval:kname->(kname->num)->V`;
    `env:kenv`;`out:kenv`;`blocks:source_lfp_datum list`]
    SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS) THEN
  ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA;distinctness "basis_kind"]);;
let SOURCE_CONTAINER_HISTORY_INSTALLED_PINNED = prove
 (`!S cval env kind checkBlock r block np out blocks.
   SetTheory S /\ source_containerHistoryInstalledState S env cval blocks /\
   source_basisPinHit block=SOME kind /\
   source_checkInductiveWith checkBlock r env block np=INR out ==>
   source_containerHistoryInstalledState S out(source_basisReading kind S cval)
    (source_basisContainerData kind S cval env blocks)`,
  MESON_TAC[SOURCE_INDUCTIVE_BASIS_FIRST;SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS]);;
let source_container_history_installed_state_theorems=[
 "SOURCE_CONTAINER_HISTORY_INSTALLED_EMPTY",SOURCE_CONTAINER_HISTORY_INSTALLED_EMPTY;
 "SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS",SOURCE_CONTAINER_HISTORY_INSTALLED_BASIS;
 "SOURCE_CONTAINER_HISTORY_INSTALLED_QUOTIENT",SOURCE_CONTAINER_HISTORY_INSTALLED_QUOTIENT;
 "SOURCE_CONTAINER_HISTORY_INSTALLED_PINNED",SOURCE_CONTAINER_HISTORY_INSTALLED_PINNED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER HISTORY INSTALLED VERIFIED] %s\n%!" name)source_container_history_installed_state_theorems;;
