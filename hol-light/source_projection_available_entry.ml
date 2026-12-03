(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* New projection entry typing is derived from the actual checker run and
   native singleton carrier. Only the checking environment carries history
   soundness; target table typing is the conclusion, never a prerequisite. *)
open Con_leche;;
open Source_container_history_services;;
open Source_table_type_laws;;
open Source_projection_checked_parts;;
open Source_projection_native_witness;;
open Source_projection_checked_body;;
open Source_projection_native_static;;
let SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY = prove
 (`!S D checkval checkEnv cval env mode support n lps np ni s prop large cv nf cvTa checked
    m fcv caps cn entry bodies i.
   SetTheory S /\ source_containerAvailableHistoryState S checkval checkEnv /\ source_verifiedChecks mode /\
   GradedTransfer S checkval checkEnv cval env /\
   source_checkSumCtor(source_core mode)support checkEnv n lps np ni s prop large cv nf cvTa=INR checked /\
   source_lfpFormerRecord S D env cval /\ source_lfpInjectionLaw S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\ Env_find env n=SOME(CIIndAll fcv caps) /\
   caps_ctors caps=[cn] /\ Env_find env cn=SOME(CICtor cv np nf) /\
   source_lfpConstructorDomains S D env /\ source_lfpTableShape D /\ source_lfpCtorSyntax D env /\
   source_lfpCtorParameters S D cval env /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval env /\
   source_lfpIndices D m=[] /\
   source_pe_levelparams entry=source_lfpLparams D /\ source_pe_numparams entry=np /\
   source_pe_structsort entry=s /\ (prop <=> uc_equiv s LZero=SOME T) /\
   (!psi. source_lfpLevel D psi=Level_eval psi s) /\
   source_structProjBodies n np nf(cv_type cv)=SOME bodies /\ i<nf /\
   source_pe_fieldsort entry=source_getDefault(source_structProjGuards(cv_type cv)np nf(SND checked))i LZero /\
   source_pe_body entry=source_getDefault bodies i(EBVar 0) /\
   source_exprParams(source_pe_levelparams entry)(source_pe_body entry) /\
   (!j. j<i ==> ?prior. Env_findProj env n j=SOME prior) ==>
   source_typeEntryLaw S cval env n i entry`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`m:num`;
    `n:kname`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;`cv:constant_val`;`np:num`;`nf:num`]
    SOURCE_LFP_PROJECTION_NATIVE_STATIC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL[`source_core mode`;`support:kenv`;`checkEnv:kenv`;`n:kname`;`lps:kname list`;`np:num`;
    `ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;
    `checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PROJECTION_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `result:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`
      (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))))))) THEN
  REWRITE_TAC[SOURCE_TYPE_ENTRY_LAW] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`us:klevel list`;`values:V list`;`major:V`;`rho:num->V`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(us:klevel list)=LENGTH(source_lfpLparams D) /\ LENGTH(values:V list)=np`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`env:kenv`;`cval:kname->(kname->num)->V`;
    `m:num`;`n:kname`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;`cv:constant_val`;`np:num`;`nf:num`;
    `phi:kname->num`;`us:klevel list`;`ps:kexpr list`;`fs:kexpr list`;`result:kexpr`;`values:V list`;`major:V`]
    SOURCE_LFP_PROJECTION_NATIVE_WITNESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `source_spineFit S cval env(Level_substFn phi(source_pe_levelparams entry)us)
    (\k. st_empty S)(APPEND ps fs)(APPEND(values:V list)xs)` ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME `source_pe_levelparams entry=source_lfpLparams D`)]
     (ASSUME `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
       (\k. st_empty S)(APPEND ps fs)(APPEND(values:V list)xs)`));ALL_TAC] THEN
  SUBGOAL_THEN `major=source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs`
    ASSUME_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[GSYM(ASSUME `source_pe_levelparams entry=source_lfpLparams D`)]
     (ASSUME `major=source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m 0 xs`));ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=
    Level_eval(Level_substFn phi(source_pe_levelparams entry)us)s` ASSUME_TAC THENL
   [ACCEPT_TAC(SPEC `Level_substFn phi(source_pe_levelparams entry)us`
      (ASSUME `!psi. source_lfpLevel D psi=Level_eval psi s`));ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S checkval checkEnv(Level_substFn phi(source_pe_levelparams entry)us)(source_core mode)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_CORE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_core mode`;`support:kenv`;`n:kname`;
    `lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
    `cvTa:constant_val`;`checked:constant_val#klevel list`;`vars:kexpr list`;`tail:kexpr`;`ps:kexpr list`;
    `fs:kexpr list`;`result:kexpr`;`fvs:kexpr list`;`body:kexpr`;`values:V list`;`xs:V list`;`m:num`;
    `major:V`;`entry:proj_entry`;`us:klevel list`;`bodies:kexpr list`;`SND(checked:constant_val#klevel list)`;
    `source_drop np(getAppArgs body)`;`i:num`;`rho:num->V`]SOURCE_CHECKED_PROJECTION_LITERAL_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_projection_available_entry_theorems=["SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY",SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION NATIVE ENTRY VERIFIED] %s\n%!" name)source_projection_available_entry_theorems;;
