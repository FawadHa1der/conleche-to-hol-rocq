(* A fresh block retains every earlier stored presentation without asserting
   that the new former declarations already have constructed LFP cores. *)
open Con_leche;;
open Source_stored_lfp_names;;
open Source_resolution_syntax;;
let SOURCE_LFP_STORED_RECORDS = new_definition
 `source_lfpStoredRecords S env cval blocks <=>
   source_lfpFormerRecords S env cval blocks /\
   source_lfpConstructorCoverage S env blocks /\ source_lfpNameCoverage env cval blocks`;;
let SOURCE_LFP_SUPPORTED_RECORDS = prove
 (`!S env cval blocks. source_lfpSupportedState S env cval blocks ==>
   source_lfpStoredRecords S env cval blocks`,
  REWRITE_TAC[SOURCE_LFP_SUPPORTED_STATE;SOURCE_LFP_READING_STATE;SOURCE_LFP_FORMER_STATE;
    SOURCE_LFP_STORED_RECORDS] THEN MESON_TAC[]);;
let SOURCE_LFP_STORED_RECORDS_EXTEND = prove
 (`!S env cval out next blocks. source_lfpStoredRecords S env cval blocks /\
   GradedTransfer S cval env next out /\ source_retainedNames cval env next out ==>
   source_lfpStoredRecords S out next blocks`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_STORED_RECORDS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n ci. Env_find env n=SOME ci ==>
    Env_find out n=SOME ci /\ (!phi. (next:kname->(kname->num)->V)n phi=cval n phi)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED;distinctness "option"];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORDS_EXTEND];
    ASM_MESON_TAC[SOURCE_LFP_CONSTRUCTOR_COVERAGE_EXTEND];
    ASM_MESON_TAC[SOURCE_LFP_NAME_COVERAGE_EXTEND]]);;
let SOURCE_LFP_PRIOR_MEMBER = prove
 (`!prior env blocks n cv caps. source_lfpFormerCover prior blocks /\
   source_lookupGrowth prior env /\ source_resolved prior n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_LFP_FORMER_COVER;SOURCE_LOOKUP_GROWTH;SOURCE_RESOLVED] THEN
  STRIP_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `ci:constant_info` ASSUME_TAC)
    (ISPEC `Env_find prior n`(cases "option")) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find prior n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "option"];ASM_MESON_TAC[]]);;
let SOURCE_LFP_PRIOR_RECORD = prove
 (`!S prior env cval blocks n cv caps. source_lfpStoredRecords S env cval blocks /\
   source_lfpFormerCover prior blocks /\ source_lookupGrowth prior env /\
   source_resolved prior n /\ Env_find env n=SOME(CIIndAll cv caps) ==>
   ?D m. MEM D blocks /\ source_nthOption(source_lfpNames D)m=SOME n /\
    source_lfpFormerRecord S D env cval /\ source_lfpConstructorDomains S D env /\
    source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
    source_lfpFormerEntry D env m n cv caps /\ cv_lparams cv=source_lfpLparams D`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`prior:kenv`;`env:kenv`;`blocks:source_lfp_datum list`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_LFP_PRIOR_MEMBER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:source_lfp_datum`(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC[`D:source_lfp_datum`;`m:num`] THEN
  SUBGOAL_THEN `source_lfpFormerRecord S D env cval` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_FORMER_RECORDS];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_CONSTRUCTOR_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_STORED_RECORDS;SOURCE_LFP_NAME_COVERAGE];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_SYNTAX_LOOKUP];
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_LEVEL_PARAMS_LOOKUP]]);;
let SOURCE_NESTED_PRIOR_HEAD = prove
 (`!prior env r d e w n us. source_resolutionCalls prior env r /\ source_constsResolve prior e /\
   source_call_whnf r env d e=INR w /\ getAppFn w=EConst n us ==> source_resolved prior n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve prior w` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESOLUTION_CALLS];ALL_TAC] THEN
  MP_TAC(SPECL[`w:kexpr`;`prior:kenv`]SOURCE_RESOLVE_HEAD) THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]);;
let source_stored_prior_records_theorems=[
 "SOURCE_LFP_SUPPORTED_RECORDS",SOURCE_LFP_SUPPORTED_RECORDS;
 "SOURCE_LFP_STORED_RECORDS_EXTEND",SOURCE_LFP_STORED_RECORDS_EXTEND;
 "SOURCE_LFP_PRIOR_MEMBER",SOURCE_LFP_PRIOR_MEMBER;
 "SOURCE_LFP_PRIOR_RECORD",SOURCE_LFP_PRIOR_RECORD;
 "SOURCE_NESTED_PRIOR_HEAD",SOURCE_NESTED_PRIOR_HEAD];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED PRIOR RECORDS VERIFIED] %s\n%!" name)source_stored_prior_records_theorems;;
