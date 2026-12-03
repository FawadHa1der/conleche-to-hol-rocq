(* Separate source repair: derive reverse abbreviation equations; every
   explicit premise access uses an actual local theorem, never bare ASSUME.
   Original statements are unchanged. Uncompiled and unsealed. *)
(* Source-only proof body. Retaining old constructor records at a temporary
   former environment does not require empty-root expansion scope there.
   The accepted current former record supplies old former presentations;
   retained names separately transport old constructor metadata and values. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_lfp_state;;
open Source_container_static_state;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_prior_records;;
open Source_resolution_reading;;
let SOURCE_LFP_PRIOR_RECORDS_AT_NEW_ROOTS_EXACT = prove
 (`!S prior priorval normalEnv cval blocks current.
   source_lfpContainerSupportedState S prior priorval blocks /\
   source_lfpContainerStaticState S priorval prior blocks /\
   source_lfpContainerFormerState S normalEnv cval(APPEND blocks[current]) /\
   source_retainedNames priorval prior cval normalEnv ==>
   source_lfpFormerRecords S normalEnv cval(APPEND blocks[current]) /\
   source_lfpFormerRecords S normalEnv cval blocks /\
   source_lfpConstructorCoverage S normalEnv blocks /\
   source_lfpNameCoverage normalEnv cval blocks /\
   source_lfpStoredRecords S normalEnv cval blocks /\
   source_lfpContainerStaticState S cval normalEnv blocks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (source_context_tactic(fun source_assumption -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;
    SOURCE_LFP_CONTAINER_READING_STATE;SOURCE_LFP_CONTAINER_FORMER_STATE]
    (source_assumption `source_lfpContainerSupportedState S prior priorval blocks`)))) THEN
  (source_context_tactic(fun source_assumption -> STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_LFP_CONTAINER_FORMER_STATE]
    (source_assumption `source_lfpContainerFormerState S normalEnv cval(APPEND blocks[current])`)))) THEN
  SUBGOAL_THEN `source_lfpFormerRecords S normalEnv cval blocks` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_FORMER_RECORDS] THEN X_GEN_TAC `D:source_lfp_datum` THEN DISCH_TAC THEN
    (source_context_tactic(fun source_assumption -> MP_TAC(SPEC `D:source_lfp_datum`(REWRITE_RULE[SOURCE_LFP_FORMER_RECORDS]
      (source_assumption `source_lfpFormerRecords S normalEnv cval(APPEND blocks[current])`))))) THEN
    ASM_REWRITE_TAC[MEM_APPEND];ALL_TAC] THEN
  SUBGOAL_THEN `!n ci. Env_find prior n=SOME ci ==> Env_find normalEnv n=SOME ci`
    ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC[`n:kname`;`ci:constant_info`] THEN DISCH_TAC THEN
    (source_context_tactic(fun source_assumption -> MP_TAC(SPEC `n:kname`(REWRITE_RULE[SOURCE_RETAINED_NAMES]
      (source_assumption `source_retainedNames priorval prior cval normalEnv`))))) THEN
    ASM_REWRITE_TAC[SOURCE_RESOLVED;distinctness "option"] THEN SIMP_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpConstructorCoverage S normalEnv blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND THEN EXISTS_TAC `prior:kenv` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpNameCoverage normalEnv cval blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_NAME_COVERAGE_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`prior:kenv`;`priorval:kname->(kname->num)->V`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpStoredRecords S normalEnv cval blocks` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_LFP_STORED_RECORDS] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpContainerStaticState S cval normalEnv blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_CONTAINER_STATIC_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`priorval:kname->(kname->num)->V`;`prior:kenv`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_fitted_prior_records_at_roots_exact_theorems=[
 "SOURCE_LFP_PRIOR_RECORDS_AT_NEW_ROOTS_EXACT",SOURCE_LFP_PRIOR_RECORDS_AT_NEW_ROOTS_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then
 failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PRIOR RECORDS AT ROOTS VERIFIED] %s\n%!" name)
 source_fitted_prior_records_at_roots_exact_theorems;;
