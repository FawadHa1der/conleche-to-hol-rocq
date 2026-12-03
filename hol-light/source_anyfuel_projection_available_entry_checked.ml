(* Source-only arbitrary-fuel direct witness/entry/table proof.
   Available history is used only in the actual checking environment.
   The original all-fuel KNOT theorem supplies its service at anyFuel;
   native raw carrier records remain in the target environment, connected
   by the existing GradedTransfer premise. No common fuel or callback added.
   Original files remain unchanged; this source is uncompiled/unsealed. *)
(* Source-only same-statement available entry proof through the explicit
   native witness / available service bridge. Uncompiled and unsealed. *)
open Con_leche;;
open Source_table_type_laws;;
open Source_anyfuel_projection_available_checked_witness;;
open Source_projection_checked_body;;
let SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED = prove
 (`!S D checkval checkEnv cval env mode anyFuel support n lps np ni s prop large cv nf cvTa checked m fcv caps cn entry bodies i.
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
   (!j. j<i ==> ?prior. Env_findProj env n j=SOME prior) ==>
   source_typeEntryLaw S cval env n i entry`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_TYPE_ENTRY_LAW] THEN
  MAP_EVERY X_GEN_TAC[`phi:kname->num`;`us:klevel list`;`values:V list`;`major:V`;`rho:num->V`] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`mode:source_mode`;`anyFuel:num`;`support:kenv`;`n:kname`;
    `lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
    `cvTa:constant_val`;`checked:constant_val#klevel list`;`m:num`;`fcv:constant_val`;`caps:ind_caps`;
    `cn:kname`;`entry:proj_entry`;`bodies:kexpr list`;`i:num`;`phi:kname->num`;`us:klevel list`;
    `values:V list`;`major:V`]SOURCE_ANYFUEL_AVAILABLE_PROJECTION_CHECKED_WITNESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps:kexpr list`(X_CHOOSE_THEN `fs:kexpr list`(X_CHOOSE_THEN `result:kexpr`
    (X_CHOOSE_THEN `vars:kexpr list`(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `fvs:kexpr list`
      (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `xs:V list` STRIP_ASSUME_TAC)))))))) THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
    `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`source_pureKnot mode anyFuel`;`support:kenv`;`n:kname`;
    `lps:kname list`;`np:num`;`ni:num`;`s:klevel`;`prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;
    `cvTa:constant_val`;`checked:constant_val#klevel list`;`vars:kexpr list`;`tail:kexpr`;`ps:kexpr list`;
    `fs:kexpr list`;`result:kexpr`;`fvs:kexpr list`;`body:kexpr`;`values:V list`;`xs:V list`;`m:num`;
    `major:V`;`entry:proj_entry`;`us:klevel list`;`bodies:kexpr list`;`SND(checked:constant_val#klevel list)`;
    `source_drop np(getAppArgs body)`;`i:num`;`rho:num->V`]SOURCE_CHECKED_PROJECTION_LITERAL_BODY) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[]]);;
let source_anyfuel_projection_available_entry_checked_theorems=[
 "SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED",SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE AVAILABLE ENTRY CHECKED VERIFIED] %s\n%!" name)source_anyfuel_projection_available_entry_checked_theorems;;
