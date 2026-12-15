(* A pure prefix view hides constants by installation counter and hides
   whole tables with their structure. Filtering is necessary before the
   legacy per-field flattening, whose lookup is otherwise ungated. *)
open Con_leche;;
open Source_block_constructors;;
open Source_table_records;;
open Source_table_flatten;;
let SOURCE_SPLIT_VIEW = new_definition
 `source_splitView fe vis=
   let cs=source_drop(LENGTH(source_fullConsts fe)-vis)(source_fullConsts fe) in
   SourceFullEnv cs(FILTER(\tbl. ~(find_const cs(source_tableStruct tbl)=NONE))(source_fullTables fe))`;;
let SOURCE_SPLIT_DROP_ZERO = prove
 (`!xs:A list. source_drop 0 xs=xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_DROP]);;
let SOURCE_SPLIT_DROP_PREFIX = prove
 (`!xs:A list. !ys. source_drop(LENGTH xs)(APPEND xs ys)=ys`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH;APPEND;SOURCE_SPLIT_DROP_ZERO;SOURCE_DROP;NOT_SUC;SUC_SUB1]);;
let SOURCE_SPLIT_FILTER_TRUE = prove
 (`!xs:A list. !P. ALL P xs ==> FILTER P xs=xs`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL;FILTER]);;
let SOURCE_SPLIT_FILTER_FALSE = prove
 (`!xs:A list. !P. ALL(\x. ~P x)xs ==> FILTER P xs=[]`,
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ALL;FILTER]);;
let SOURCE_SPLIT_PREFIX_CONSTANTS = prove
 (`!before after new.
   source_fullConsts after=APPEND new(source_fullConsts before) ==>
   source_fullConsts(source_splitView after(LENGTH(source_fullConsts before)))=source_fullConsts before`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_VIEW;LET_DEF;LET_END_DEF;SOURCE_FULL_CONSTS;LENGTH_APPEND;ADD_SUB;
    SOURCE_SPLIT_DROP_PREFIX]);;
let SOURCE_SPLIT_PREFIX_EXACT = prove
 (`!before after new newTables.
   source_fullTablesWF before /\
   source_fullConsts after=APPEND new(source_fullConsts before) /\
   source_fullTables after=APPEND newTables(source_fullTables before) /\
   ALL(\tbl. source_fullFind before(source_tableStruct tbl)=NONE)newTables ==>
   source_splitView after(LENGTH(source_fullConsts before))=before`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_VIEW;LET_DEF;LET_END_DEF;LENGTH_APPEND;ADD_SUB;SOURCE_SPLIT_DROP_PREFIX;
    FILTER_APPEND] THEN
  SUBGOAL_THEN `FILTER(\tbl. ~(find_const(source_fullConsts before)(source_tableStruct tbl)=NONE))newTables=[]`
    SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_SPLIT_FILTER_FALSE THEN ASM_REWRITE_TAC[GSYM SOURCE_FULL_FIND];ALL_TAC] THEN
  SUBGOAL_THEN `FILTER(\tbl. ~(find_const(source_fullConsts before)(source_tableStruct tbl)=NONE))
    (source_fullTables before)=source_fullTables before` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_SPLIT_FILTER_TRUE THEN
    REWRITE_TAC[GSYM SOURCE_FULL_FIND] THEN
    UNDISCH_TAC `source_fullTablesWF before` THEN REWRITE_TAC[SOURCE_FULL_TABLES_WF] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT2);ALL_TAC] THEN
  REWRITE_TAC[APPEND;SOURCE_FULL_ENV_REBUILD]);;
let SOURCE_SPLIT_VIEW_FIND = prove
 (`!fe vis n. source_fullFind(source_splitView fe vis)n=
   find_const(source_drop(LENGTH(source_fullConsts fe)-vis)(source_fullConsts fe))n`,
  REWRITE_TAC[SOURCE_SPLIT_VIEW;LET_DEF;LET_END_DEF;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS]);;
let source_split_view_theorems=[
 "SOURCE_SPLIT_DROP_ZERO",SOURCE_SPLIT_DROP_ZERO;
 "SOURCE_SPLIT_DROP_PREFIX",SOURCE_SPLIT_DROP_PREFIX;
 "SOURCE_SPLIT_FILTER_TRUE",SOURCE_SPLIT_FILTER_TRUE;
 "SOURCE_SPLIT_FILTER_FALSE",SOURCE_SPLIT_FILTER_FALSE;
 "SOURCE_SPLIT_PREFIX_CONSTANTS",SOURCE_SPLIT_PREFIX_CONSTANTS;
 "SOURCE_SPLIT_PREFIX_EXACT",SOURCE_SPLIT_PREFIX_EXACT;
 "SOURCE_SPLIT_VIEW_FIND",SOURCE_SPLIT_VIEW_FIND];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT VIEW VERIFIED] %s\n%!" name)source_split_view_theorems;;
