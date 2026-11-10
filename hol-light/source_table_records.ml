(* Whole projection tables retain metadata even when there are no fields. *)
open Con_leche;;
open Source_inference;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_nest_context;;
let source_proj_table_INDUCT,source_proj_table_RECURSION = define_type
 "source_proj_table = SourceProjTable kname (kname list) num kname num klevel (kexpr list) (klevel list)";;
let SOURCE_TABLE_STRUCT = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableStruct(SourceProjTable s lps np ctor nf ss bodies guards)=s`;;
let SOURCE_TABLE_LEVELPARAMS = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableLevelParams(SourceProjTable s lps np ctor nf ss bodies guards)=lps`;;
let SOURCE_TABLE_NUMPARAMS = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableNumParams(SourceProjTable s lps np ctor nf ss bodies guards)=np`;;
let SOURCE_TABLE_CTOR = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableCtor(SourceProjTable s lps np ctor nf ss bodies guards)=ctor`;;
let SOURCE_TABLE_NUMFIELDS = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableNumFields(SourceProjTable s lps np ctor nf ss bodies guards)=nf`;;
let SOURCE_TABLE_SORT = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableSort(SourceProjTable s lps np ctor nf ss bodies guards)=ss`;;
let SOURCE_TABLE_BODIES = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableBodies(SourceProjTable s lps np ctor nf ss bodies guards)=bodies`;;
let SOURCE_TABLE_GUARDS = new_recursive_definition source_proj_table_RECURSION
 `!s lps np ctor nf ss bodies guards. source_tableGuards(SourceProjTable s lps np ctor nf ss bodies guards)=guards`;;
let SOURCE_TABLE_ENTRY = new_definition
 `source_tableEntry tbl i=MK_proj_entry(source_tableStruct tbl)i(source_tableLevelParams tbl)(source_tableNumParams tbl)
   (source_tableCtor tbl)(source_tableNumFields tbl)(source_getDefault(source_tableBodies tbl)i(EBVar 0))
   (source_getDefault(source_tableGuards tbl)i LZero)(source_tableSort tbl)`;;
let SOURCE_TABLE_ENTRIES = new_definition
 `source_tableEntries tbl=MAP(source_tableEntry tbl)(list_of_seq I(source_tableNumFields tbl))`;;
let SOURCE_FLATTEN_TABLES = new_definition
 `source_flattenTables tables=source_flat(MAP source_tableEntries tables)`;;
let source_full_env_INDUCT,source_full_env_RECURSION = define_type
 "source_full_env = SourceFullEnv (constant_info list) (source_proj_table list)";;
let SOURCE_FULL_CONSTS = new_recursive_definition source_full_env_RECURSION
 `!cs tables. source_fullConsts(SourceFullEnv cs tables)=cs`;;
let SOURCE_FULL_TABLES = new_recursive_definition source_full_env_RECURSION
 `!cs tables. source_fullTables(SourceFullEnv cs tables)=tables`;;
let SOURCE_FLATTEN_ENV = new_definition
 `source_flattenEnv fe=MK_env(source_fullConsts fe)(source_flattenTables(source_fullTables fe))`;;
let SOURCE_FULL_EMPTY = new_definition `source_fullEmpty=SourceFullEnv [] []`;;
let SOURCE_FULL_FIND = new_definition
 `source_fullFind fe n=find_const(source_fullConsts fe)n`;;
let SOURCE_FULL_FIND_TABLE = new_definition
 `source_fullFindTable fe n=if source_fullFind fe n=NONE then NONE
   else source_find(\tbl. source_tableStruct tbl=n)(source_fullTables fe)`;;
let SOURCE_FULL_FIND_PROJ = new_definition
 `source_fullFindProj fe n i=source_optionBind(source_fullFindTable fe n)(\tbl.
   if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i) else NONE)`;;
let SOURCE_FULL_ADD_CONST = new_definition
 `source_fullAddConst ci fe=SourceFullEnv(CONS ci(source_fullConsts fe))(source_fullTables fe)`;;
let SOURCE_FULL_ADD_TABLE = new_definition
 `source_fullAddTable tbl fe=SourceFullEnv(source_fullConsts fe)(CONS tbl(source_fullTables fe))`;;
let SOURCE_FULL_SET_CONSTS = new_definition
 `source_fullSetConsts cs fe=SourceFullEnv cs(source_fullTables fe)`;;
let SOURCE_TABLE_REBUILD = prove
 (`!tbl. SourceProjTable(source_tableStruct tbl)(source_tableLevelParams tbl)(source_tableNumParams tbl)(source_tableCtor tbl)
   (source_tableNumFields tbl)(source_tableSort tbl)(source_tableBodies tbl)(source_tableGuards tbl)=tbl`,
  MATCH_MP_TAC source_proj_table_INDUCT THEN REWRITE_TAC[SOURCE_TABLE_STRUCT;SOURCE_TABLE_LEVELPARAMS;SOURCE_TABLE_NUMPARAMS;
   SOURCE_TABLE_CTOR;SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_SORT;SOURCE_TABLE_BODIES;SOURCE_TABLE_GUARDS]);;
let SOURCE_FULL_ENV_REBUILD = prove
 (`!fe. SourceFullEnv(source_fullConsts fe)(source_fullTables fe)=fe`,
  MATCH_MP_TAC source_full_env_INDUCT THEN REWRITE_TAC[SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_FLATTEN_FIND = prove
 (`!fe n. Env_find(source_flattenEnv fe)n=source_fullFind fe n`,
  REWRITE_TAC[SOURCE_FLATTEN_ENV;ENV_FIND;env_consts;SOURCE_FULL_FIND]);;
let SOURCE_TABLE_ENTRIES_LENGTH = prove
 (`!tbl. LENGTH(source_tableEntries tbl)=source_tableNumFields tbl`,
  REWRITE_TAC[SOURCE_TABLE_ENTRIES;LENGTH_MAP;LENGTH_LIST_OF_SEQ]);;
let SOURCE_TABLE_ZERO_ENTRIES = prove
 (`!tbl. source_tableNumFields tbl=0 ==> source_tableEntries tbl=[]`,
  SIMP_TAC[SOURCE_TABLE_ENTRIES;list_of_seq;MAP]);;
let SOURCE_FULL_ADDED_TABLE_PRESENT = prove
 (`!tbl fe. ~(source_fullFind fe(source_tableStruct tbl)=NONE) ==>
   source_fullFindTable(source_fullAddTable tbl fe)(source_tableStruct tbl)=SOME tbl`,
  SIMP_TAC[SOURCE_FULL_FIND_TABLE;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;SOURCE_FIND]);;
let SOURCE_FULL_ZERO_TABLE_PRESENCE = prove
 (`!tbl fe. source_tableNumFields tbl=0 /\ ~(source_fullFind fe(source_tableStruct tbl)=NONE) ==>
   source_fullFindTable(source_fullAddTable tbl fe)(source_tableStruct tbl)=SOME tbl /\
   (!i. source_fullFindProj(source_fullAddTable tbl fe)(source_tableStruct tbl)i=NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SOURCE_FULL_ADDED_TABLE_PRESENT;SOURCE_FULL_FIND_PROJ;SOURCE_OPTION_BIND;LT]);;
let SOURCE_FLATTEN_ADD_CONST = prove
 (`!ci fe. source_flattenEnv(source_fullAddConst ci fe)=
   MK_env(CONS ci(env_consts(source_flattenEnv fe)))(env_tables(source_flattenEnv fe))`,
  REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_CONST;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;env_consts;env_tables]);;
let SOURCE_FLATTEN_SET_CONSTS = prove
 (`!cs fe. source_flattenEnv(source_fullSetConsts cs fe)=MK_env cs(env_tables(source_flattenEnv fe)) /\
   source_fullTables(source_fullSetConsts cs fe)=source_fullTables fe`,
  REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS;SOURCE_FULL_TABLES;env_tables]);;
let source_table_records_theorems = [
 "SOURCE_TABLE_REBUILD",SOURCE_TABLE_REBUILD;
 "SOURCE_FULL_ENV_REBUILD",SOURCE_FULL_ENV_REBUILD;
 "SOURCE_FLATTEN_FIND",SOURCE_FLATTEN_FIND;
 "SOURCE_TABLE_ENTRIES_LENGTH",SOURCE_TABLE_ENTRIES_LENGTH;
 "SOURCE_TABLE_ZERO_ENTRIES",SOURCE_TABLE_ZERO_ENTRIES;
 "SOURCE_FULL_ADDED_TABLE_PRESENT",SOURCE_FULL_ADDED_TABLE_PRESENT;
 "SOURCE_FULL_ZERO_TABLE_PRESENCE",SOURCE_FULL_ZERO_TABLE_PRESENCE;
 "SOURCE_FLATTEN_ADD_CONST",SOURCE_FLATTEN_ADD_CONST;
 "SOURCE_FLATTEN_SET_CONSTS",SOURCE_FLATTEN_SET_CONSTS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE RECORDS VERIFIED] %s\n%!" name)source_table_records_theorems;;
