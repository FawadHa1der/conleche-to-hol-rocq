(* Persistent records cover exactly positive-parameter container queries.
   Native zero-parameter formers need no generic constructor representation. *)
open Con_leche;;
open Source_positive_container_coverage;;
open Source_positivity_expansion_scope;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_names;;
open Source_stored_prior_records;;
open Source_stored_lfp_signature;;
open Source_target_major;;
open Source_nest_context;;
open Source_nest_records;;
let SOURCE_LFP_CONTAINER_FORMER_STATE = new_definition
 `source_lfpContainerFormerState S env cval blocks <=>
   source_lfpFormerRecords S env cval blocks /\ source_posExpansionScope env blocks []`;;
let SOURCE_LFP_CONTAINER_READING_STATE = new_definition
 `source_lfpContainerReadingState S env cval blocks <=>
   source_lfpContainerFormerState S env cval blocks /\ source_lfpConstructorCoverage S env blocks`;;
let SOURCE_LFP_CONTAINER_SUPPORTED_STATE = new_definition
 `source_lfpContainerSupportedState S env cval blocks <=>
   source_lfpContainerReadingState S env cval blocks /\ source_lfpNameCoverage env cval blocks`;;
let SOURCE_LFP_SCOPE_CONTAINER_COVER = prove
 (`!env blocks. source_posExpansionScope env blocks [] ==> source_lfpContainerCover env blocks`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_COVER] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`np:num`;`cs:(constant_val#num)list`] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`blocks:source_lfp_datum list`;`[]:kname list`;`n:kname`;`np:num`;`cs:(constant_val#num)list`]
    SOURCE_POS_EXPANSION_POSITIVE_MEMBER) THEN ASM_REWRITE_TAC[MEM]);;
let SOURCE_LFP_CONTAINER_COVER_EMPTY = prove
 (`source_lfpContainerCover Env_empty []`,
  REWRITE_TAC[SOURCE_LFP_CONTAINER_COVER;SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;
   SOURCE_CTXFIND;ENV_EMPTY;ENV_FIND;env_consts;find_const;distinctness "option"]);;
let SOURCE_LFP_CONTAINER_SUPPORTED_EMPTY = prove
 (`!S cval. source_lfpContainerSupportedState S Env_empty cval []`,
  REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
   SOURCE_LFP_CONTAINER_FORMER_STATE;SOURCE_LFP_FORMER_RECORDS;SOURCE_POS_EXPANSION_SCOPE_EMPTY;
   SOURCE_LFP_CONSTRUCTOR_COVERAGE;SOURCE_LFP_NAME_COVERAGE;MEM]);;
let SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS = prove
 (`!S env cval blocks. source_lfpContainerSupportedState S env cval blocks ==>
   source_lfpStoredRecords S env cval blocks /\ source_lfpContainerCover env blocks`,
  REWRITE_TAC[SOURCE_LFP_CONTAINER_SUPPORTED_STATE;SOURCE_LFP_CONTAINER_READING_STATE;
   SOURCE_LFP_CONTAINER_FORMER_STATE;SOURCE_LFP_STORED_RECORDS] THEN MESON_TAC[SOURCE_LFP_SCOPE_CONTAINER_COVER]);;
let SOURCE_LFP_CONTAINER_STATE_FIND = prove
 (`!S env cval blocks n np cs cv caps.
   source_lfpContainerFormerState S env cval blocks /\
   source_targetCtorsOf env n=SOME(np,cs) /\ 0<np /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpFormerEntry D env m n cv caps /\
    cv_lparams cv=source_lfpLparams D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_CONTAINER_FORMER_STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_lfpContainerCover env blocks` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_SCOPE_CONTAINER_COVER THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:kname`;`np:num`;`cs:(constant_val#num)list`]
    (REWRITE_RULE[SOURCE_LFP_CONTAINER_COVER](ASSUME `source_lfpContainerCover env blocks`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]]);;
let source_container_lfp_state_theorems=[
 "SOURCE_LFP_SCOPE_CONTAINER_COVER",SOURCE_LFP_SCOPE_CONTAINER_COVER;
 "SOURCE_LFP_CONTAINER_COVER_EMPTY",SOURCE_LFP_CONTAINER_COVER_EMPTY;
 "SOURCE_LFP_CONTAINER_SUPPORTED_EMPTY",SOURCE_LFP_CONTAINER_SUPPORTED_EMPTY;
 "SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS",SOURCE_LFP_CONTAINER_SUPPORTED_RECORDS;
 "SOURCE_LFP_CONTAINER_STATE_FIND",SOURCE_LFP_CONTAINER_STATE_FIND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER LFP STATE VERIFIED] %s\n%!" name)source_container_lfp_state_theorems;;
