(* This variant consumes the available history of the actual temporary
   former environment. Its core service is derived internally; the sealed
   full-history predecessor remains unchanged. *)
(* Actual singleton-table installation types every new entry in the
   enlarged environment, using checked constructor execution and the native
   carrier. Recursive and erased carriers are included. *)
open Con_leche;;
open Source_basis_grading;;
open Source_inference;;
open Source_table_records;;
open Source_table_field_laws;;
open Source_table_graded_transfer;;
open Source_projection_install;;
open Source_table_type_laws;;
open Source_table_scope;;
open Source_projection_table_native;;
open Source_projection_available_entry;;
let SOURCE_AVAILABLE_STRUCT_PROJ_TABLE_TYPES_NATIVE = prove
 (`!S D checkval checkEnv cval mode support n lps np ni s prop large cv nf cvTa checked
    m fcv caps cn fe out.
   SetTheory S /\ source_containerAvailableHistoryState S checkval checkEnv /\ source_verifiedChecks mode /\
   GradedTransfer S checkval checkEnv cval(source_flattenEnv fe) /\
   source_checkSumCtor(source_core mode)support checkEnv n lps np ni s prop large cv nf cvTa=INR checked /\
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
  UNDISCH_TAC `source_checkStructProjTable n cn lps np nf s
    (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))cv fe=INR out` THEN
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `bodies:kexpr list` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `tbl=SourceProjTable n lps np cn nf s bodies
    (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list)))` THEN
  SUBGOAL_THEN `out=source_fullAddTable tbl fe` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`cval:kname->(kname->num)->V`;
    `fe:source_full_env`;`tbl:source_proj_table`]SOURCE_FULL_ADD_TABLE_NATIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_THEN STRIP_ASSUME_TAC] THEN
  SUBGOAL_THEN `GradedTransfer S checkval checkEnv cval(source_flattenEnv(source_fullAddTable tbl fe))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER];ALL_TAC] THEN
  SUBGOAL_THEN `!name. Env_find(source_flattenEnv(source_fullAddTable tbl fe))name=
    Env_find(source_flattenEnv fe)name` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_FULL_ADD_TABLE_TYPES THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN EXPAND_TAC "tbl" THEN REWRITE_TAC[SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_STRUCT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `source_exprParams lps(source_getDefault bodies i(EBVar 0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL[`bodies:kexpr list`;
      `\body. ~source_hasFvar body /\ source_exprParams lps body /\
        source_constsResolve(source_flattenEnv fe)body /\ looseBVarsBounded(np+1)body`;
      `i:num`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];MESON_TAC[]];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`D:source_lfp_datum`;`checkval:kname->(kname->num)->V`;`checkEnv:kenv`;
    `cval:kname->(kname->num)->V`;`source_flattenEnv(source_fullAddTable tbl fe)`;
    `mode:source_mode`;`support:kenv`;`n:kname`;`lps:kname list`;`np:num`;`ni:num`;`s:klevel`;
    `prop:bool`;`large:bool`;`cv:constant_val`;`nf:num`;`cvTa:constant_val`;
    `checked:constant_val#klevel list`;`m:num`;`fcv:constant_val`;`caps:ind_caps`;`cn:kname`;
    `source_tableEntry tbl i`;`bodies:kexpr list`;`i:num`]SOURCE_AVAILABLE_NATIVE_PROJECTION_ENTRY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "tbl" THEN
    REWRITE_TAC[SOURCE_TABLE_ENTRY;SOURCE_TABLE_STRUCT;SOURCE_TABLE_LEVELPARAMS;SOURCE_TABLE_NUMPARAMS;
      SOURCE_TABLE_CTOR;SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_BODIES;SOURCE_TABLE_GUARDS;SOURCE_TABLE_SORT;
      SOURCE_PE_LEVELPARAMS;SOURCE_PE_NUMPARAMS;SOURCE_PE_STRUCTSORT;SOURCE_PE_FIELDSORT;SOURCE_PE_BODY] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    EXISTS_TAC `source_tableEntry(SourceProjTable n lps np cn nf s bodies
      (source_structProjGuards(cv_type cv)np nf(SND(checked:constant_val#klevel list))))j` THEN
    REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP;SOURCE_TABLE_STRUCT;SOURCE_TABLE_NUMFIELDS] THEN
    ASM_MESON_TAC[LT_TRANS];
    EXPAND_TAC "tbl" THEN REWRITE_TAC[]]);;
let source_projection_available_table_types_theorems=[
 "SOURCE_AVAILABLE_STRUCT_PROJ_TABLE_TYPES_NATIVE",SOURCE_AVAILABLE_STRUCT_PROJ_TABLE_TYPES_NATIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE TYPES NATIVE VERIFIED] %s\n%!" name)source_projection_available_table_types_theorems;;
