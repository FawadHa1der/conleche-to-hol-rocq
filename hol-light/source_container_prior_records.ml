(* The actual positive container query selects a prior stored presentation. *)
open Con_leche;;
open Source_stored_prior_records;;
open Source_positive_container_coverage;;
open Source_stored_lfp_names;;
open Source_stored_lfp_state;;
open Source_stored_lfp_domain_state;;
open Source_stored_lfp_former;;
open Source_stored_lfp_signature;;
let SOURCE_LFP_CONTAINER_PRIOR_RECORD = prove
 (`!S prior env cval blocks n cv caps np cs. source_lfpStoredRecords S env cval blocks /\
   source_lfpPriorContainerCover prior env blocks /\
   source_targetCtorsOf env n=SOME(np,cs) /\ 0<np /\
   source_resolved prior n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:kname`;`np:num`;`cs:(constant_val#num)list`]
    (REWRITE_RULE[SOURCE_LFP_PRIOR_CONTAINER_COVER]
      (ASSUME `source_lfpPriorContainerCover prior env blocks`))) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_CONSTRUCTOR_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_NAME_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]]);;
let source_container_prior_records_theorems=[
 "SOURCE_LFP_CONTAINER_PRIOR_RECORD",SOURCE_LFP_CONTAINER_PRIOR_RECORD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER PRIOR RECORDS VERIFIED] %s\n%!" name)source_container_prior_records_theorems;;
