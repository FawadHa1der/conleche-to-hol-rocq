(* The actual basis branch initializes Eq's native datum and retains all
   earlier generated records. Native zero-parameter formers keep their
   original interpretations without fabricated constructor injections. *)
open Con_leche;;
open Source_container_supported_transfer;;
open Source_container_lfp_state;;
open Source_basis_container_scope;;
open Source_native_eq_basis_record;;
open Source_native_eq_datum;;
open Source_native_eq_signature;;
open Source_basis_native;;
open Source_history_basis_records;;
let SOURCE_BASIS_CONTAINER_DATA = new_definition
 `source_basisContainerData kind S cval env blocks=
   if kind=BasisEq then APPEND blocks[source_nativeEqDatum S cval env] else blocks`;;
let SOURCE_BASIS_CONTAINER_DATA_SCOPE = prove
 (`!kind S cval env out blocks.
   source_posExpansionScope env blocks [] /\ source_checkBasis env kind=INR out ==>
   source_posExpansionScope out(source_basisContainerData kind S cval env blocks)[]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_BASIS_EXPANSION_SCOPE THEN
  MAP_EVERY EXISTS_TAC[`kind:basis_kind`;`env:kenv`;`blocks:source_lfp_datum list`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM_APPEND;MEM];
    DISCH_TAC THEN ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN
    MAP_EVERY EXISTS_TAC[`source_nativeEqDatum S cval env`;`0`] THEN
    REWRITE_TAC[MEM_APPEND;MEM;SOURCE_NATIVE_EQ_DATUM_RAW;SOURCE_NATIVE_EQ_NTH_SINGLETON]]);;
let SOURCE_LFP_CONTAINER_SUPPORTED_BASIS = prove
 (`!kind S cval env out blocks.
   SetTheory S /\ source_lfpContainerSupportedState S env cval blocks /\ source_checkBasis env kind=INR out ==>
   source_lfpContainerSupportedState S out(source_basisReading kind S cval)
    (source_basisContainerData kind S cval env blocks)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `GradedTransfer S cval env(source_basisReading kind S cval)out /\
    source_retainedNames cval env(source_basisReading kind S cval)out` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BASIS_TRANSFER;SOURCE_BASIS_RETAINED_NAMES];ALL_TAC] THEN
  SUBGOAL_THEN `source_posExpansionScope out(source_basisContainerData kind S cval env blocks)[]` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BASIS_CONTAINER_DATA_SCOPE THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE];ALL_TAC] THEN
  ASM_CASES_TAC `kind=BasisEq` THENL
   [UNDISCH_TAC `source_posExpansionScope out(source_basisContainerData kind S cval env blocks)[]` THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `kind=BasisEq`]) THEN
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_APPEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN
    ASM_REWRITE_TAC[SOURCE_NATIVE_EQ_DATUM_RAW] THEN
    MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`out:kenv`]
      SOURCE_NATIVE_EQ_BASIS_RECORD) THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    UNDISCH_TAC `source_posExpansionScope out(source_basisContainerData kind S cval env blocks)[]` THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SOURCE_BASIS_CONTAINER_DATA] THEN
    MATCH_MP_TAC SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[]]);;
let source_basis_container_state_theorems=[
 "SOURCE_BASIS_CONTAINER_DATA_SCOPE",SOURCE_BASIS_CONTAINER_DATA_SCOPE;
 "SOURCE_LFP_CONTAINER_SUPPORTED_BASIS",SOURCE_LFP_CONTAINER_SUPPORTED_BASIS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BASIS CONTAINER STATE VERIFIED] %s\n%!" name)source_basis_container_state_theorems;;
