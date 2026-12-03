(* The actual firing guard establishes positivity at the original caller
   valuation, using the checked generated class and constructor metadata. *)
open Con_leche;;
open Source_stored_nonprop_level;;
open Source_stored_fire_expected_levels;;
open Source_stored_lfp_state;;
open Source_stored_lfp_signature;;
let SOURCE_STORED_NONPROP_CALLER_LEVEL = prove
 (`!S D env next m n former caps ctor nf find cv rp major rhss rl us args phi.
   source_sortGuardState env /\ source_lfpFormerRecord S D env next /\
   source_lfpFormerEntry D env m n former caps /\ source_nthOption(source_lfpNames D)m=SOME n /\
   source_lfpCtorReturnArity D m ctor nf /\ cv_lparams ctor=source_lfpLparams D /\
   MEM rl(source_tgtStoredRules find cv rp major rhss) /\
   source_targetCtorLevels major ctor=source_majorLevels major /\
   ALL(source_levelParams(cv_lparams cv))(source_majorLevels major) /\ LENGTH us=LENGTH(cv_lparams cv) /\
   source_iotaCtorNeverProp env ctor(FST(source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp)) ==>
   ~(source_lfpLevel D(Level_substFn(Level_substFn phi(cv_lparams cv)us)(source_lfpLparams D)(source_majorLevels major))=0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cv_lparams former=source_lfpLparams D` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_LEVEL_PARAMS_LOOKUP THEN MAP_EVERY EXISTS_TAC[`env:kenv`;`m:num`;`n:kname`;`caps:ind_caps`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[SOURCE_LFP_FORMER_RECORD;SOURCE_LFP_FORMER_ENTRY];ALL_TAC] THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`major:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`;`us:klevel list`;`ctor:constant_val`;`args:kexpr list`;`phi:kname->num`]SOURCE_STORED_FIRE_EXPECTED_VALUATION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ASSUME `cv_lparams ctor=source_lfpLparams D`;
      ASSUME `source_targetCtorLevels major ctor=source_majorLevels major`])] THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`env:kenv`;`m:num`;`n:kname`;`former:constant_val`;`caps:ind_caps`;`ctor:constant_val`;`nf:num`;
    `FST(source_recFireComparands rl(cv_lparams cv)us(cv_lparams ctor)args rp)`;`phi:kname->num`]SOURCE_STORED_NONPROP_LEVEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]]);;
let source_stored_nonprop_caller_level_theorems=["SOURCE_STORED_NONPROP_CALLER_LEVEL",SOURCE_STORED_NONPROP_CALLER_LEVEL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED NONPROP CALLER LEVEL VERIFIED] %s\n%!" name)source_stored_nonprop_caller_level_theorems;;
