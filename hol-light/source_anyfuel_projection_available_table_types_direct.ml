(* Source-only arbitrary-fuel direct witness/entry/table proof.
   Available history is used only in the actual checking environment.
   The original all-fuel KNOT theorem supplies its service at anyFuel;
   native raw carrier records remain in the target environment, connected
   by the existing GradedTransfer premise. No common fuel or callback added.
   Original files remain unchanged; this source is uncompiled/unsealed. *)
(* Source-only literal-table proof derivative. The exact original theorem
   statement is preserved. No abbreviation is introduced, and the prior-field
   lookup is selected from the exact local theorem, not a searched universal.
   Uncompiled/unsealed; no source or semantic premise is strengthened. *)
(* Source-only directed table join. The theorem statement is unchanged;
   entry metadata and earlier-field lookup come from the actual table run. *)
(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* Actual singleton-table installation types every new entry in the
   enlarged environment, using checked constructor execution and the native
   carrier. Recursive and erased carriers are included. *)
open Con_leche;;
open Source_context_exact;;
open Source_basis_grading;;
open Source_inference;;
open Source_table_records;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
open Source_projection_install;;
open Source_table_type_laws;;
open Source_table_scope;;
open Source_projection_table_native;;
open Source_anyfuel_projection_available_entry_checked;;
open Source_projection_accepted_table_entries_exact;;
let SOURCE_ANYFUEL_AVAILABLE_TABLE_TYPES_DIRECT = prove
 (`!S D checkval checkEnv cval mode anyFuel support n lps np ni s prop large cv nf cvTa checked m fcv caps cn fe out.
   SetTheory S /\ source_containerAvailableHistoryState S checkval checkEnv /\ source_verifiedChecks mode /\
   GradedTransfer S checkval checkEnv cval(source_flattenEnv fe) /\
   source_checkSumCtor(source_pureKnot mode anyFuel)support checkEnv n lps np ni s prop large cv nf cvTa=INR checked /\
   source_lfpFormerRecord S D(source_flattenEnv fe)cval /\ source_lfpInjectionLaw S D /\
   source_nthOption(source_lfpNames D)m=SOME n /\
   Env_find(source_flattenEnv fe)n=SOME(CIIndAll fcv caps) /\ caps_ctors caps=[cn] /\
   Env_find(source_flattenEnv fe)cn=SOME(CICtor cv np nf) /\
   source_lfpConstructorDomains S D(source_flattenEnv fe) /\ source_lfpTableShape D /\
   source_lfpCtorSyntax D(source_flattenEnv fe) /\ source_lfpCtorParameters S D cval(source_flattenEnv fe) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv fe) /\
   source_lfpIndices D m=[] /\ lps=source_lfpLparams D /\
   (prop <=> uc_equiv s LZero=SOME T) /\ (!psi. source_lfpLevel D psi=Level_eval psi s) /\
   source_projectionTypes S cval(source_flattenEnv fe) /\
   source_checkStructProjTable n cn lps np nf s
    (source_structProjGuards(cv_type cv)np nf(SND checked))cv fe=INR out ==>
   source_projectionTypes S cval(source_flattenEnv out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:kname`;`cn:kname`;`lps:kname list`;`np:num`;`nf:num`;`s:klevel`;
    `source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list))`;
    `cv:constant_val`;`fe:source_full_env`;`out:source_full_env`]SOURCE_ACCEPTED_TABLE_ENTRY_INPUTS_EXACT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `bodies:kexpr list`(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(LABEL_TAC "acceptedEntries"))))) THEN
  SUBGOAL_THEN `out=source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe` SUBST_ALL_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;
    `fe:source_full_env`;`(SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))):source_proj_table`]SOURCE_FULL_ADD_TABLE_NATIVE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S checkval checkEnv cval(source_flattenEnv(source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER]];ALL_TAC] THEN
  SUBGOAL_THEN `!name. Env_find(source_flattenEnv(source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe))name=
    Env_find(source_flattenEnv fe)name` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FULL_ADD_TABLE_TYPES THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i<nf` ASSUME_TAC THENL
   [UNDISCH_TAC `i<source_tableNumFields (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list))))` THEN REWRITE_TAC[SOURCE_TABLE_NUMFIELDS];ALL_TAC] THEN
  USE_THEN "acceptedEntries"(MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `!j. j<i ==> ?prior. Env_findProj(source_flattenEnv(source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe))n j=SOME prior`
    ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXISTS_TAC `source_tableEntry (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) j` THEN
    (source_context_tactic(fun source_assumption -> MATCH_MP_TAC(SPEC `j:num`
      (source_assumption `!j. j<i ==> Env_findProj(source_flattenEnv(source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe))n j=
        SOME(source_tableEntry (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) j)`)))) THEN
    FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
    `cval:kname->(kname->num)->V`;`source_flattenEnv(source_fullAddTable (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) fe)`;
    `mode:source_mode`;`anyFuel:num`;`support:kenv`;`n:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;
    `prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;
    `checked:constant_val#klevel list`;`m:num`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;
    `source_tableEntry (SourceProjTable n lps np cn nf s bodies (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))) i`;`bodies:kexpr list`;`i:num`]SOURCE_ANYFUEL_AVAILABLE_NATIVE_PROJECTION_ENTRY_CHECKED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST[FIRST_ASSUM ACCEPT_TAC;ASM_REWRITE_TAC[]];
    REWRITE_TAC[SOURCE_TABLE_STRUCT]]);;
let source_anyfuel_projection_available_table_types_direct_theorems=[
 "SOURCE_ANYFUEL_AVAILABLE_TABLE_TYPES_DIRECT",SOURCE_ANYFUEL_AVAILABLE_TABLE_TYPES_DIRECT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE AVAILABLE TABLE DIRECT VERIFIED] %s\n%!" name)source_anyfuel_projection_available_table_types_direct_theorems;;
