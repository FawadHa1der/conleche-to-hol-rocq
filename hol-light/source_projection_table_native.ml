(* Native carrier records survive actual whole-table installation. This
   transfer supplies no typing law for the new projection entries. *)
open Con_leche;;
open Source_table_records;;
open Source_table_graded_transfer;;
open Source_resolution_reading;;
open Source_stored_lfp_state;;
open Source_stored_lfp_ctor_domains;;
open Source_stored_ctor_syntax;;
open Source_stored_ctor_parameters;;
open Source_ctor_retained_names;;
let SOURCE_FULL_ADD_TABLE_RETAINED_NAMES = prove
 (`!cval fe tbl. source_retainedNames cval(source_flattenEnv fe)cval
   (source_flattenEnv(source_fullAddTable tbl fe))`,
  REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;
    SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS]);;
let SOURCE_FULL_ADD_TABLE_NATIVE = prove
 (`!S D cval fe tbl.
   source_lfpFormerRecord S D(source_flattenEnv fe)cval /\
   source_lfpConstructorDomains S D(source_flattenEnv fe) /\
   source_lfpCtorSyntax D(source_flattenEnv fe) /\
   source_lfpCtorParameters S D cval(source_flattenEnv fe) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval(source_flattenEnv fe) ==>
   source_lfpFormerRecord S D(source_flattenEnv(source_fullAddTable tbl fe))cval /\
   source_lfpConstructorDomains S D(source_flattenEnv(source_fullAddTable tbl fe)) /\
   source_lfpCtorSyntax D(source_flattenEnv(source_fullAddTable tbl fe)) /\
   source_lfpCtorParameters S D cval(source_flattenEnv(source_fullAddTable tbl fe)) /\
   source_retainedNames(source_lfpFrozenValues D)(source_lfpFrozenEnv D)cval
     (source_flattenEnv(source_fullAddTable tbl fe))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n ci. Env_find(source_flattenEnv fe)n=SOME ci ==>
    Env_find(source_flattenEnv(source_fullAddTable tbl fe))n=SOME ci` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS];ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_LFP_FORMER_RECORD_EXTEND THEN
    MAP_EVERY EXISTS_TAC[`source_flattenEnv fe`;`cval:kname->(kname->num)->V`] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER];
    MATCH_MP_TAC SOURCE_LFP_CONSTRUCTOR_DOMAINS_EXTEND THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_SYNTAX_EXTEND THEN
    EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOURCE_LFP_CTOR_PARAMETERS_RETAINED THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_RETAINED_NAMES];
    MATCH_MP_TAC SOURCE_RETAINED_NAMES_TRANS THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`source_flattenEnv fe`] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_RETAINED_NAMES]]);;
let source_projection_table_native_theorems=[
 "SOURCE_FULL_ADD_TABLE_RETAINED_NAMES",SOURCE_FULL_ADD_TABLE_RETAINED_NAMES;
 "SOURCE_FULL_ADD_TABLE_NATIVE",SOURCE_FULL_ADD_TABLE_NATIVE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PROJECTION TABLE NATIVE VERIFIED] %s\n%!" name)source_projection_table_native_theorems;;
