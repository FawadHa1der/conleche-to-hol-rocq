(* Persistent semantic records, constructor domains and raw readings move
   through the actual installer independently of its operational scope. *)
open Con_leche;;
open Source_container_lfp_state;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_resolution_reading;;
open Source_declaration_checks;;
let SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER = prove
 (`!S env cval next nextval blocks.
   source_lfpContainerSupportedState S env cval blocks /\ GradedTransfer S cval env nextval next /\
   source_retainedNames cval env nextval next /\ source_posExpansionScope next blocks [] ==>
   source_lfpContainerSupportedState S next nextval blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
   SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[]]);;
let SOURCE_LFP_CONTAINER_SUPPORTED_APPEND = prove
 (`!S env cval next nextval blocks D.
   source_lfpContainerSupportedState S env cval blocks /\ GradedTransfer S cval env nextval next /\
   source_retainedNames cval env nextval next /\ source_lfpFormerRecord S D next nextval /\
   source_lfpConstructorDomains S D next /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)nextval next /\
   source_posExpansionScope next(APPEND blocks[D])[] ==>
   source_lfpContainerSupportedState S next nextval(APPEND blocks[D])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
   SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_APPEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_LFP_FORMER_RECORDS_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_COVERAGE_APPEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND THEN EXISTS_TAC `env:kenv` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];
    MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_APPEND THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`env:kenv`;`cval:kname->(kname->num)->V`] THEN ASM_REWRITE_TAC[]]);;
let source_container_supported_transfer_theorems=[
 "SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER",SOURCE_LFP_CONTAINER_SUPPORTED_TRANSFER;
 "SOURCE_LFP_CONTAINER_SUPPORTED_APPEND",SOURCE_LFP_CONTAINER_SUPPORTED_APPEND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER SUPPORTED TRANSFER VERIFIED] %s\n%!" name)source_container_supported_transfer_theorems;;
