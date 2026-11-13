(* Projection-body support is checked by the real table installer and is
   preserved across constant growth, including empty whole-table records. *)
open Con_leche;;
open Source_resolution_declaration_store;;
let SOURCE_TABLE_RESOLVED = new_definition
 `source_tableResolved support tbl <=> ALL(source_constsResolve support)(source_tableBodies tbl)`;;
let SOURCE_FULL_TABLES_RESOLVED = new_definition
 `source_fullTablesResolved fe <=> ALL(source_tableResolved(source_flattenEnv fe))(source_fullTables fe)`;;
let SOURCE_RESOLVE_DEFAULT = prove
 (`!xs support i. ALL(source_constsResolve support)xs ==> source_constsResolve support(source_getDefault xs i(EBVar 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[ALL_EL]);;
let SOURCE_TABLE_RESOLVED_ENTRIES = prove
 (`!support tbl. source_tableResolved support tbl ==> ALL(\entry. source_constsResolve support(source_pe_body entry))(source_tableEntries tbl)`,
  REWRITE_TAC[SOURCE_TABLE_RESOLVED] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_TABLE_ENTRIES;ALL_MAP] THEN REWRITE_TAC[GSYM ALL_MEM;o_THM;SOURCE_TABLE_ENTRY;SOURCE_PE_BODY] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVE_DEFAULT THEN ASM_REWRITE_TAC[]);;
let SOURCE_FLATTEN_RESOLVED_ENTRIES = prove
 (`!tables support. ALL(source_tableResolved support)tables ==>
   ALL(\entry. source_constsResolve support(source_pe_body entry))(source_flattenTables tables)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;ALL];
    REWRITE_TAC[ALL;SOURCE_FLATTEN_TABLES_CONS;ALL_APPEND] THEN ASM_MESON_TAC[SOURCE_TABLE_RESOLVED_ENTRIES]]);;
let SOURCE_FULL_PROJECTION_RESOLVED = prove
 (`!fe. source_fullTablesResolved fe ==> source_resolutionProjections(source_flattenEnv fe)(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_RESOLVED;SOURCE_RESOLUTION_PROJECTIONS;SOURCE_FLATTEN_ENV;ENV_FINDPROJ;env_tables] THEN
  MESON_TAC[SOURCE_FLATTEN_RESOLVED_ENTRIES;SOURCE_FIND_PROJ_ALL]);;
let SOURCE_TABLE_RESOLVED_GROW = prove
 (`!env out tbl. source_namesGrow env out /\ source_tableResolved env tbl ==> source_tableResolved out tbl`,
  REWRITE_TAC[SOURCE_TABLE_RESOLVED;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_RESOLVE_NAMES_GROW]);;
let SOURCE_FULL_TABLES_RESOLVED_GROW = prove
 (`!fe out. source_fullTablesResolved fe /\ source_fullTables out=source_fullTables fe /\
   source_namesGrow(source_flattenEnv fe)(source_flattenEnv out) ==> source_fullTablesResolved out`,
  REWRITE_TAC[SOURCE_FULL_TABLES_RESOLVED;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_TABLE_RESOLVED_GROW]);;
let SOURCE_FULL_SET_TABLES_RESOLVED = prove
 (`!fe env. source_fullTablesResolved fe /\ source_presentGrowth(source_flattenEnv fe)env ==>
   source_fullTablesResolved(source_fullSetConsts(env_consts env)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FULL_TABLES_RESOLVED_GROW THEN EXISTS_TAC `fe:source_full_env` THEN
  ASM_REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES] THEN
  UNDISCH_TAC `source_presentGrowth(source_flattenEnv fe)env` THEN
  REWRITE_TAC[GSYM SOURCE_NAMES_GROW_PRESENT;SOURCE_NAMES_GROW;SOURCE_RESOLVED;ENV_FIND;
    SOURCE_FLATTEN_ENV;SOURCE_FULL_CONSTS;env_consts]);;
let SOURCE_FULL_EMPTY_TABLES_RESOLVED = prove
 (`source_fullTablesResolved source_fullEmpty`,REWRITE_TAC[SOURCE_FULL_TABLES_RESOLVED;SOURCE_FULL_EMPTY;SOURCE_FULL_TABLES;ALL]);;
let SOURCE_STRUCT_TABLE_RESOLVED = prove
 (`!t c lps np nf sort guards cv fe out. source_fullTablesResolved fe /\
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==> source_fullTablesResolved out`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_namesGrow(source_flattenEnv fe)
   (source_flattenEnv(source_fullAddTable(SourceProjTable t lps np c nf sort bodies guards)fe))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NAMES_SAME_CONSTS THEN REWRITE_TAC[SOURCE_FLATTEN_ENV;env_consts;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FULL_ADD_TABLE]) THEN
  REWRITE_TAC[SOURCE_FULL_TABLES_RESOLVED;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_TABLES;ALL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_TABLE_RESOLVED_GROW THEN EXISTS_TAC `source_flattenEnv fe` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SOURCE_TABLE_RESOLVED;SOURCE_TABLE_BODIES] THEN RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FULL_TABLES_RESOLVED;GSYM ALL_MEM]) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    ASM_MESON_TAC[SOURCE_TABLE_RESOLVED_GROW]]);;
let SOURCE_BLOCK_TABLES_RESOLVED = prove
 (`!entries p fe out. source_fullTablesResolved fe /\ source_checkBlockTables p entries fe=INR out ==> source_fullTablesResolved out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];
    SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,`h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_TABLE_RESOLVED]]);;
let source_resolution_table_store_theorems=[
 "SOURCE_RESOLVE_DEFAULT",SOURCE_RESOLVE_DEFAULT;
 "SOURCE_TABLE_RESOLVED_ENTRIES",SOURCE_TABLE_RESOLVED_ENTRIES;
 "SOURCE_FLATTEN_RESOLVED_ENTRIES",SOURCE_FLATTEN_RESOLVED_ENTRIES;
 "SOURCE_FULL_PROJECTION_RESOLVED",SOURCE_FULL_PROJECTION_RESOLVED;
 "SOURCE_TABLE_RESOLVED_GROW",SOURCE_TABLE_RESOLVED_GROW;
 "SOURCE_FULL_TABLES_RESOLVED_GROW",SOURCE_FULL_TABLES_RESOLVED_GROW;
 "SOURCE_FULL_SET_TABLES_RESOLVED",SOURCE_FULL_SET_TABLES_RESOLVED;
 "SOURCE_FULL_EMPTY_TABLES_RESOLVED",SOURCE_FULL_EMPTY_TABLES_RESOLVED;
 "SOURCE_STRUCT_TABLE_RESOLVED",SOURCE_STRUCT_TABLE_RESOLVED;
 "SOURCE_BLOCK_TABLES_RESOLVED",SOURCE_BLOCK_TABLES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION TABLE STORE VERIFIED] %s\n%!" name)source_resolution_table_store_theorems;;
