(* Source-only arbitrary-fuel direct witness/entry/table proof.
   Available history is used only in the actual checking environment.
   The original all-fuel KNOT theorem supplies its service at anyFuel;
   native raw carrier records remain in the target environment, connected
   by the existing GradedTransfer premise. No common fuel or callback added.
   Original files remain unchanged; this source is uncompiled/unsealed. *)
(* Source-only concrete service/carrier linkage. The accepted constructor
   run supplies the raw telescope and exact field check. Native target
   records supply a literal carrier witness. Available checking history
   supplies the core service at the same substituted levels. No field or
   semantic callback is assumed; all source originals are preserved. *)
open Con_leche;;
open Source_context_exact;;
open Source_container_history_services;;
open Source_table_type_laws;;
open Source_projection_checked_parts;;
open Source_projection_native_witness;;
open Source_projection_native_static;;
let SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS = prove
 (`!S D checkval checkEnv cval env mode anyFuel support n lps np ni s prop large cv nf cvTa checked
    m fcv caps cn entry bodies i phi us values major.
   SetTheory S /\ source_containerAvailableHistoryState S checkval checkEnv /\ source_verifiedChecks mode /\
   GradedTransfer S checkval checkEnv cval env /\
   source_checkSumCtor(source_pureKnot mode anyFuel)support checkEnv n lps np ni s prop large cv nf cvTa=INR checked /\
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
   (!j. j<i ==> ?prior. Env_findProj env n j=SOME prior) /\
   LENGTH us=LENGTH(source_pe_levelparams entry) /\
   LENGTH(values:V list)=source_pe_numparams entry /\ source_entryFireOk entry us /\
   spine_slots S(source_projectionHead S cval env phi n us)values /\
   st_IsTy S(spine_apps S(source_projectionHead S cval env phi n us)values) /\
   st_mem S major(spine_apps S(source_projectionHead S cval env phi n us)values) ==>
   ?ps fs result vars tail fvs body xs.
    cv_type cv=source_mkPis(APPEND ps fs)result /\ LENGTH(ps:kexpr list)=np /\ LENGTH(fs:kexpr list)=nf /\
    source_openPisAtFvars np(cv_type cv)0=SOME(vars,tail) /\
    source_openPisAtFvars nf tail np=SOME(fvs,body) /\
    LENGTH(values:V list)=np /\ LENGTH(xs:V list)=nf /\
    source_spineFit S cval env(Level_substFn phi(source_pe_levelparams entry)us)
      (\k. st_empty S)(APPEND ps fs)(APPEND values xs) /\
    source_checkStructFieldSortsI(source_pureKnot mode anyFuel)checkEnv prop large s np fvs
      (source_drop np(getAppArgs body))nf=INR(SND checked) /\
    major=source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs /\
    source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=
      Level_eval(Level_substFn phi(source_pe_levelparams entry)us)s /\
    source_callsSound S checkval checkEnv(Level_substFn phi(source_pe_levelparams entry)us)(source_pureKnot mode anyFuel)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;`env:kenv`;`m:num`;
    `n:kname`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;`cv:constant_val`;`np:num`;`nf:num`]
    SOURCE_LFP_PROJECTION_NATIVE_STATIC) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN STRIP_ASSUME_TAC] THEN
  MP_TAC(SPECL[`source_pureKnot mode anyFuel`;`support:kenv`;`checkEnv:kenv`;`n:kname`;`lps:kname list`;`np:num`;
    `ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;
    `checked:constant_val#klevel list`]SOURCE_SUM_CTOR_PROJECTION_PARTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `result:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`
      (X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC))))))) THEN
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
   [(source_context_tactic(fun source_assumption -> ACCEPT_TAC(REWRITE_RULE[GSYM(source_assumption `source_pe_levelparams entry=source_lfpLparams D`)]
     (source_assumption `source_spineFit S cval env(Level_substFn phi(source_lfpLparams D)us)
       (\k. st_empty S)(APPEND ps fs)(APPEND(values:V list)xs)`))));ALL_TAC] THEN
  SUBGOAL_THEN `major=source_lfpInjection D(Level_substFn phi(source_pe_levelparams entry)us)m 0 xs`
    ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> ACCEPT_TAC(REWRITE_RULE[GSYM(source_assumption `source_pe_levelparams entry=source_lfpLparams D`)]
     (source_assumption `major=source_lfpInjection D(Level_substFn phi(source_lfpLparams D)us)m 0 xs`))));ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpLevel D(Level_substFn phi(source_pe_levelparams entry)us)=
    Level_eval(Level_substFn phi(source_pe_levelparams entry)us)s` ASSUME_TAC THENL
   [(source_context_tactic(fun source_assumption -> ACCEPT_TAC(SPEC `Level_substFn phi(source_pe_levelparams entry)us`
      (source_assumption `!psi. source_lfpLevel D psi=Level_eval psi s`))));ALL_TAC] THEN
  SUBGOAL_THEN `source_callsSound S checkval checkEnv(Level_substFn phi(source_pe_levelparams entry)us)(source_pureKnot mode anyFuel)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL[`S:st_ops`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
      `Level_substFn phi(source_pe_levelparams entry)us`]
      SOURCE_CONTAINER_AVAILABLE_HISTORY_STATE_KNOT) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL[`anyFuel:num`;`mode:source_mode`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ps:kexpr list`;`fs:kexpr list`;`result:kexpr`;`vars:kexpr list`;
    `tail:kexpr`;`fvs:kexpr list`;`body:kexpr`;`xs:V list`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_anyfuel_projection_available_checked_witness_theorems=[
 "SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS",SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE AVAILABLE CHECKED WITNESS VERIFIED] %s\n%!" name)source_anyfuel_projection_available_checked_witness_theorems;;
