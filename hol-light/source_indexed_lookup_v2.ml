(* Explicit lambda-token repair; the archived first source remains intact. *)
(* Canonical index lookup agrees with the whole-table prefix view. The
   duplicate-name condition is needed only for lowering visibility: an
   invisible newest duplicate must not expose an older duplicate. *)
open Con_leche;;
open Source_indexed_env;;
open Source_split_view;;
open Source_declaration_checks;;
open Source_table_records;;
open Source_block_shape;;
open Source_block_constructors;;
let SOURCE_INDEX_READ_BUILD_FULL = prove
 (`!cs bound n. LENGTH cs<=bound ==> source_indexRead(source_indexBuild cs)bound n=find_const cs n`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_BUILD;SOURCE_INDEX_READ;find_const];ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `LENGTH(t:constant_info list)<bound` ASSUME_TAC THENL
     [UNDISCH_TAC `LENGTH(CONS h t:constant_info list)<=bound` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SOURCE_INDEX_READ]) THEN
    UNDISCH_TAC `LENGTH(CONS h t:constant_info list)<=bound` THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;
let SOURCE_INDEX_DROP_ABSENT = prove
 (`!cs k n. find_const cs n=NONE ==> find_const(source_drop k cs)n=NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_DROP;find_const] THEN
  REPEAT GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[find_const;distinctness "option"]) THEN
  ASM_MESON_TAC[]);;
let SOURCE_INDEX_NAME_ABSENT = prove
 (`!cs n. ~MEM n(MAP ci_name cs) ==> find_const cs n=NONE`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MAP;MEM;find_const] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEX_READ_BUILD_PREFIX = prove
 (`!cs k n. source_nameNodup(MAP ci_name cs) ==>
   source_indexRead(source_indexBuild cs)k n=find_const(source_drop(LENGTH cs-k)cs)n`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INDEX_BUILD;SOURCE_INDEX_READ;SOURCE_DROP;find_const];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MAP;SOURCE_NAME_NODUP] THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(t:constant_info list)<k` THENL
   [SUBGOAL_THEN `LENGTH(CONS h t:constant_info list)<=k /\ LENGTH(CONS h t:constant_info list)-k=0`
     STRIP_ASSUME_TAC THENL [REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
    ASM_SIMP_TAC[SOURCE_INDEX_READ_BUILD_FULL;SOURCE_SPLIT_DROP_ZERO];ALL_TAC] THEN
  SUBGOAL_THEN `~(LENGTH(CONS h t:constant_info list)-k=0) /\
    (LENGTH(CONS h t:constant_info list)-k)-1=LENGTH(t:constant_info list)-k`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC;ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_DROP] THEN
  ASM_CASES_TAC `ci_name h=n` THENL
   [ASM_REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD] THEN
    MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC SOURCE_INDEX_DROP_ABSENT THEN
    MATCH_MP_TAC SOURCE_INDEX_NAME_ABSENT THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SOURCE_INDEX_READ;SOURCE_INDEX_BUILD] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SOURCE_INDEX_READ]) THEN ASM_REWRITE_TAC[]]);;
let SOURCE_INDEXED_MAKE_FIND = prove
 (`!env n. source_indexedFind(source_indexedMake env)n=source_fullFind env n`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `source_indexedFind(source_indexedMake env)n=
    source_indexRead(source_indexBuild(source_fullConsts env))(LENGTH(source_fullConsts env))n`
    SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_MAP;SOURCE_INDEXED_VISIBLE;
      SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_EMPTY_BASE;find_const;LENGTH;ADD_CLAUSES;
      SOURCE_INDEX_READ];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FULL_FIND] THEN MATCH_MP_TAC SOURCE_INDEX_READ_BUILD_FULL THEN REWRITE_TAC[LE_REFL]);;
let SOURCE_INDEXED_RESTRICT_FIND = prove
 (`!env k n. source_nameNodup(MAP ci_name(source_fullConsts env)) ==>
   source_indexedFind(source_indexedRestrict(source_indexedMake env)k)n=
     source_fullFind(source_splitView env k)n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_INDEXED_FIND;SOURCE_INDEXED_RESTRICT;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_MAP;
    SOURCE_INDEXED_VISIBLE;SOURCE_INDEXED_BASE;SOURCE_INDEXED_OVERLAY;SOURCE_INDEXED_EMPTY_BASE;
    find_const;LENGTH;ADD_CLAUSES;SOURCE_SPLIT_VIEW_FIND;GSYM SOURCE_INDEX_READ] THEN
  ASM_MESON_TAC[SOURCE_INDEX_READ_BUILD_PREFIX]);;
let SOURCE_INDEX_TABLE_BUILD_FIND = prove
 (`!ts n. source_indexTableBuild ts n=source_find(\tbl. source_tableStruct tbl=n)ts`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_INDEX_TABLE_BUILD;SOURCE_FIND]);;
let SOURCE_INDEXED_MAKE_TABLE = prove
 (`!env n. source_indexedFindTable(source_indexedMake env)n=source_fullFindTable env n`,
  REWRITE_TAC[SOURCE_INDEXED_FIND_TABLE;SOURCE_INDEXED_MAKE_FIND;SOURCE_FULL_FIND_TABLE;
    SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_TABLES;SOURCE_INDEXED_BASE;
    SOURCE_INDEXED_EMPTY_BASE;SOURCE_INDEX_TABLE_BUILD_FIND] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `source_find(\tbl. source_tableStruct tbl=n)(source_fullTables env)`(cases "option")) THEN
  REWRITE_TAC[]);;
let SOURCE_INDEX_FILTER_TABLE = prove
 (`!ts cs n. ~(find_const cs n=NONE) ==>
   source_find(\tbl. source_tableStruct tbl=n)(FILTER(\tbl. ~(find_const cs(source_tableStruct tbl)=NONE))ts)=
   source_find(\tbl. source_tableStruct tbl=n)ts`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[FILTER;SOURCE_FIND] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `source_tableStruct h=n` THEN ASM_REWRITE_TAC[SOURCE_FIND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FIND] THEN ASM_MESON_TAC[]);;
let SOURCE_INDEXED_RESTRICT_TABLE = prove
 (`!env k n. source_nameNodup(MAP ci_name(source_fullConsts env)) ==>
   source_indexedFindTable(source_indexedRestrict(source_indexedMake env)k)n=
    source_fullFindTable(source_splitView env k)n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_FIND_TABLE;SOURCE_INDEXED_RESTRICT_FIND;SOURCE_FULL_FIND_TABLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `source_indexedRawTable(source_indexedRestrict(source_indexedMake env)k)n=
    source_find(\tbl. source_tableStruct tbl=n)(source_fullTables env)` SUBST1_TAC THENL
   [REWRITE_TAC[SOURCE_INDEXED_RAW_TABLE;SOURCE_INDEXED_RESTRICT;SOURCE_INDEXED_MAKE;SOURCE_INDEXED_TABLES;
      SOURCE_INDEXED_BASE;SOURCE_INDEXED_EMPTY_BASE;SOURCE_INDEX_TABLE_BUILD_FIND] THEN
    STRUCT_CASES_TAC(ISPEC `source_find(\tbl. source_tableStruct tbl=n)(source_fullTables env)`(cases "option")) THEN
    REWRITE_TAC[];ALL_TAC] THEN
  UNDISCH_TAC `~(source_fullFind(source_splitView env k)n=NONE)` THEN
  REWRITE_TAC[SOURCE_SPLIT_VIEW_FIND;SOURCE_SPLIT_VIEW;LET_DEF;LET_END_DEF;SOURCE_FULL_TABLES] THEN
  DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_INDEX_FILTER_TABLE THEN
  FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_INDEXED_RESTRICT_PROJ = prove
 (`!env k n i. source_nameNodup(MAP ci_name(source_fullConsts env)) ==>
   source_indexedFindProj(source_indexedRestrict(source_indexedMake env)k)n i=
    source_fullFindProj(source_splitView env k)n i`,
  SIMP_TAC[SOURCE_INDEXED_FIND_PROJ;SOURCE_FULL_FIND_PROJ;SOURCE_INDEXED_RESTRICT_TABLE]);;
let SOURCE_INDEXED_PREFIX_EXACT = prove
 (`!before after new newTables.
   source_nameNodup(MAP ci_name(source_fullConsts after)) /\ source_fullTablesWF before /\
   source_fullConsts after=APPEND new(source_fullConsts before) /\
   source_fullTables after=APPEND newTables(source_fullTables before) /\
   ALL(\tbl. source_fullFind before(source_tableStruct tbl)=NONE)newTables ==>
   (!n. source_indexedFind(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))n=
      source_fullFind before n) /\
   (!n. source_indexedFindTable(source_indexedRestrict(source_indexedMake after)(LENGTH(source_fullConsts before)))n=
      source_fullFindTable before n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`before:source_full_env`;`after:source_full_env`;
                `new:constant_info list`;`newTables:source_proj_table list`]
               SOURCE_SPLIT_PREFIX_EXACT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[SOURCE_INDEXED_RESTRICT_FIND;SOURCE_INDEXED_RESTRICT_TABLE]);;
let source_indexed_lookup_theorems=[
 "SOURCE_INDEX_READ_BUILD_FULL",SOURCE_INDEX_READ_BUILD_FULL;
 "SOURCE_INDEX_DROP_ABSENT",SOURCE_INDEX_DROP_ABSENT;
 "SOURCE_INDEX_NAME_ABSENT",SOURCE_INDEX_NAME_ABSENT;
 "SOURCE_INDEX_READ_BUILD_PREFIX",SOURCE_INDEX_READ_BUILD_PREFIX;
 "SOURCE_INDEXED_MAKE_FIND",SOURCE_INDEXED_MAKE_FIND;
 "SOURCE_INDEXED_RESTRICT_FIND",SOURCE_INDEXED_RESTRICT_FIND;
 "SOURCE_INDEX_TABLE_BUILD_FIND",SOURCE_INDEX_TABLE_BUILD_FIND;
 "SOURCE_INDEXED_MAKE_TABLE",SOURCE_INDEXED_MAKE_TABLE;
 "SOURCE_INDEX_FILTER_TABLE",SOURCE_INDEX_FILTER_TABLE;
 "SOURCE_INDEXED_RESTRICT_TABLE",SOURCE_INDEXED_RESTRICT_TABLE;
 "SOURCE_INDEXED_RESTRICT_PROJ",SOURCE_INDEXED_RESTRICT_PROJ;
 "SOURCE_INDEXED_PREFIX_EXACT",SOURCE_INDEXED_PREFIX_EXACT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE INDEXED LOOKUP VERIFIED] %s\n%!" name)source_indexed_lookup_theorems;;
