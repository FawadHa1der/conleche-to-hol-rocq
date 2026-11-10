(* Whole-table presence and uniqueness survive constant growth and insertion. *)
open Con_leche;;
open Source_block_shape;;
open Source_table_records;;
open Source_table_flatten;;
open Source_projection_install;;
let SOURCE_FIND_NONE_ALL = prove
 (`!xs P. source_find P xs=NONE <=> ALL(\x. ~P x)xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_FIND;ALL] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"]);;
let SOURCE_FULL_EMPTY_TABLES_WF = prove
 (`source_fullTablesWF source_fullEmpty`,
  REWRITE_TAC[SOURCE_FULL_TABLES_WF;SOURCE_FULL_EMPTY;SOURCE_FULL_TABLES;SOURCE_TABLES_UNIQUE;ALL]);;
let SOURCE_FULL_ADD_CONST_TABLES_WF = prove
 (`!fe ci. source_fullTablesWF fe ==> source_fullTablesWF(source_fullAddConst ci fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_WF;SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;find_const] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\tbl. ~(find_const(source_fullConsts fe)(source_tableStruct tbl)=NONE))(source_fullTables fe)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[distinctness "option"]);;
let SOURCE_FULL_SET_CONSTS_TABLES_WF = prove
 (`!fe cs. source_fullTablesWF fe /\
   (!n. ~(source_fullFind fe n=NONE) ==> ~(find_const cs n=NONE)) ==>
   source_fullTablesWF(source_fullSetConsts cs fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_WF;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;GSYM ALL_MEM] THEN
  MESON_TAC[]);;
let SOURCE_FULL_ADD_TABLE_COMPONENTS = prove
 (`!fe tbl n. source_fullTables(source_fullAddTable tbl fe)=CONS tbl(source_fullTables fe) /\
   source_fullFind(source_fullAddTable tbl fe)n=source_fullFind fe n`,
  REWRITE_TAC[SOURCE_FULL_ADD_TABLE;SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS]);;
let SOURCE_FULL_ADD_TABLE_WF = prove
 (`!fe tbl. source_fullTablesWF fe /\ ~(source_fullFind fe(source_tableStruct tbl)=NONE) /\
   source_fullFindTable fe(source_tableStruct tbl)=NONE ==> source_fullTablesWF(source_fullAddTable tbl fe)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_TABLES_WF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\other. ~(source_tableStruct other=source_tableStruct tbl))(source_fullTables fe)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SOURCE_FIND_NONE_ALL] THEN
    UNDISCH_TAC `source_fullFindTable fe(source_tableStruct tbl)=NONE` THEN
    ASM_REWRITE_TAC[SOURCE_FULL_FIND_TABLE];
    ASM_REWRITE_TAC[SOURCE_FULL_ADD_TABLE_COMPONENTS;SOURCE_TABLES_UNIQUE;ALL]]);;
let SOURCE_STRUCT_PROJ_TABLE_WF = prove
 (`!t c lps np nf sort guards cv fe out. source_fullTablesWF fe /\
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==> source_fullTablesWF out`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_FULL_ADD_TABLE_WF THEN ASM_REWRITE_TAC[SOURCE_TABLE_STRUCT]);;
let source_table_invariant_theorems = [
 "SOURCE_FIND_NONE_ALL",SOURCE_FIND_NONE_ALL;
 "SOURCE_FULL_EMPTY_TABLES_WF",SOURCE_FULL_EMPTY_TABLES_WF;
 "SOURCE_FULL_ADD_CONST_TABLES_WF",SOURCE_FULL_ADD_CONST_TABLES_WF;
 "SOURCE_FULL_SET_CONSTS_TABLES_WF",SOURCE_FULL_SET_CONSTS_TABLES_WF;
 "SOURCE_FULL_ADD_TABLE_COMPONENTS",SOURCE_FULL_ADD_TABLE_COMPONENTS;
 "SOURCE_FULL_ADD_TABLE_WF",SOURCE_FULL_ADD_TABLE_WF;
 "SOURCE_STRUCT_PROJ_TABLE_WF",SOURCE_STRUCT_PROJ_TABLE_WF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE INVARIANT VERIFIED] %s\n%!" name)source_table_invariant_theorems;;
