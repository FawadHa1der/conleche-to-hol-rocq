(* Lookup refinement from whole tables to per-field views, including empties. *)
open Con_leche;;
open Source_block_shape;;
open Source_nest_syntax;;
open Source_table_records;;
let SOURCE_TABLES_UNIQUE = new_recursive_definition list_RECURSION
 `(source_tablesUnique [] <=> T) /\
  (!tbl rest. source_tablesUnique(CONS tbl rest) <=>
   ALL(\other. ~(source_tableStruct other=source_tableStruct tbl))rest /\ source_tablesUnique rest)`;;
let SOURCE_FULL_TABLES_WF = new_definition
 `source_fullTablesWF fe <=> source_tablesUnique(source_fullTables fe) /\
   ALL(\tbl. ~(source_fullFind fe(source_tableStruct tbl)=NONE))(source_fullTables fe)`;;
let SOURCE_INDEX_RANGE_MEM = prove
 (`!n i. MEM i(list_of_seq I n) <=> i<n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[list_of_seq;MEM_APPEND;MEM;I_THM;LT] THEN MESON_TAC[]);;
let SOURCE_TABLE_ENTRY_KEYS = prove
 (`!tbl i. pe_struct(source_tableEntry tbl i)=source_tableStruct tbl /\ pe_idx(source_tableEntry tbl i)=i`,
  REWRITE_TAC[SOURCE_TABLE_ENTRY;pe_struct;pe_idx]);;
let SOURCE_TABLE_MAP_FIND_PROJ = prove
 (`!indices tbl n i. find_proj(MAP(source_tableEntry tbl)indices)n i=
   if n=source_tableStruct tbl /\ MEM i indices then SOME(source_tableEntry tbl i) else NONE`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP;MEM;find_proj];
    REPEAT GEN_TAC THEN REWRITE_TAC[MAP;find_proj;SOURCE_TABLE_ENTRY_KEYS;MEM] THEN
    ASM_CASES_TAC `n=source_tableStruct tbl` THEN ASM_CASES_TAC `h:num=i` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
let SOURCE_TABLE_ENTRIES_FIND_PROJ = prove
 (`!tbl n i. find_proj(source_tableEntries tbl)n i=
   if n=source_tableStruct tbl /\ i<source_tableNumFields tbl then SOME(source_tableEntry tbl i) else NONE`,
  REWRITE_TAC[SOURCE_TABLE_ENTRIES;SOURCE_TABLE_MAP_FIND_PROJ;SOURCE_INDEX_RANGE_MEM]);;
let SOURCE_FIND_PROJ_APPEND_EXACT = prove
 (`!xs ys n i. find_proj(APPEND xs ys)n i=match find_proj xs n i with SOME entry -> SOME entry | NONE -> find_proj ys n i`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND;find_proj] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_FLATTEN_TABLES_CONS = prove
 (`!tbl rest. source_flattenTables(CONS tbl rest)=APPEND(source_tableEntries tbl)(source_flattenTables rest)`,
  REWRITE_TAC[SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT]);;
let SOURCE_FLATTEN_TABLES_NO_NAME = prove
 (`!tables n i. ALL(\tbl. ~(source_tableStruct tbl=n))tables ==> find_proj(source_flattenTables tables)n i=NONE`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;find_proj];
    REPEAT GEN_TAC THEN REWRITE_TAC[ALL;SOURCE_FLATTEN_TABLES_CONS;SOURCE_FIND_PROJ_APPEND_EXACT;SOURCE_TABLE_ENTRIES_FIND_PROJ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `~(n=source_tableStruct h)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]]);;
let SOURCE_TABLES_FLATTEN_LOOKUP = prove
 (`!tables n i. source_tablesUnique tables ==>
   find_proj(source_flattenTables tables)n i=
   source_optionBind(source_find(\tbl. source_tableStruct tbl=n)tables)(\tbl.
    if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i) else NONE)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;find_proj;SOURCE_FIND;SOURCE_OPTION_BIND];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TABLES_UNIQUE] THEN STRIP_TAC THEN
    REWRITE_TAC[SOURCE_FLATTEN_TABLES_CONS;SOURCE_FIND_PROJ_APPEND_EXACT;SOURCE_TABLE_ENTRIES_FIND_PROJ;SOURCE_FIND] THEN
    ASM_CASES_TAC `source_tableStruct h=n` THENL
     [UNDISCH_TAC `source_tableStruct h=n` THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      ASM_REWRITE_TAC[SOURCE_OPTION_BIND] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SOURCE_FLATTEN_TABLES_NO_NAME THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `~(n=source_tableStruct h)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[]]] THEN ASM_MESON_TAC[]);;
let SOURCE_FULL_PROJECTION_REFINEMENT = prove
 (`!fe n i. source_fullTablesWF fe ==>
   Env_findProj(source_flattenEnv fe)n i=source_fullFindProj fe n i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_TABLES_WF] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ENV_FINDPROJ;SOURCE_FLATTEN_ENV;env_tables;SOURCE_TABLES_FLATTEN_LOOKUP;SOURCE_FULL_FIND_PROJ;SOURCE_FULL_FIND_TABLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_find(\tbl. source_tableStruct tbl=n)(source_fullTables fe)=NONE` SUBST1_TAC THENL
   [MP_TAC(ISPEC `source_find(\tbl. source_tableStruct tbl=n)(source_fullTables fe)`(cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC(X_CHOOSE_THEN `tbl:source_proj_table` ASSUME_TAC)) THEN
    MP_TAC(ISPECL[`source_fullTables fe`;`\tbl. source_tableStruct tbl=n`;`tbl:source_proj_table`]SOURCE_FIND_SOME) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    UNDISCH_TAC `ALL(\tbl. ~(source_fullFind fe(source_tableStruct tbl)=NONE))(source_fullTables fe)` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `tbl:source_proj_table`) THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_OPTION_BIND]]);;
let source_table_flatten_theorems = [
 "SOURCE_INDEX_RANGE_MEM",SOURCE_INDEX_RANGE_MEM;
 "SOURCE_TABLE_ENTRY_KEYS",SOURCE_TABLE_ENTRY_KEYS;
 "SOURCE_TABLE_MAP_FIND_PROJ",SOURCE_TABLE_MAP_FIND_PROJ;
 "SOURCE_TABLE_ENTRIES_FIND_PROJ",SOURCE_TABLE_ENTRIES_FIND_PROJ;
 "SOURCE_FIND_PROJ_APPEND_EXACT",SOURCE_FIND_PROJ_APPEND_EXACT;
 "SOURCE_FLATTEN_TABLES_CONS",SOURCE_FLATTEN_TABLES_CONS;
 "SOURCE_FLATTEN_TABLES_NO_NAME",SOURCE_FLATTEN_TABLES_NO_NAME;
 "SOURCE_TABLES_FLATTEN_LOOKUP",SOURCE_TABLES_FLATTEN_LOOKUP;
 "SOURCE_FULL_PROJECTION_REFINEMENT",SOURCE_FULL_PROJECTION_REFINEMENT];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE FLATTEN VERIFIED] %s\n%!" name)source_table_flatten_theorems;;
