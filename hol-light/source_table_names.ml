(* Whole tables retain resolved constructor names. Former presence comes from
   the already checked whole-table well-formedness invariant. *)
open Con_leche;;
open Source_inference;;
open Source_block_shape;;
open Source_table_records;;
open Source_table_flatten;;
open Source_projection_install;;
open Source_block_retention;;
open Source_projection_persistence;;
let SOURCE_FULL_TABLE_CTORS = new_definition
 `source_fullTableCtors fe <=> ALL(\tbl. ~(source_fullFind fe(source_tableCtor tbl)=NONE))(source_fullTables fe)`;;
let SOURCE_FULL_TABLE_LOOKUP = prove
 (`!fe sn tbl. source_fullFindTable fe sn=SOME tbl ==>
   ~(source_fullFind fe sn=NONE) /\ MEM tbl(source_fullTables fe) /\ source_tableStruct tbl=sn`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FULL_FIND_TABLE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option"] THEN MESON_TAC[SOURCE_FIND_SOME]);;
let SOURCE_FULL_PROJECTION_LOOKUP = prove
 (`!fe sn i entry. source_fullFindProj fe sn i=SOME entry ==>
   ?tbl. source_fullFindTable fe sn=SOME tbl /\ i<source_tableNumFields tbl /\ entry=source_tableEntry tbl i`,
  REWRITE_TAC[SOURCE_FULL_FIND_PROJ;SOURCE_OPTION_BIND_SOME] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `tbl:source_proj_table`STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `tbl:source_proj_table` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(if i<source_tableNumFields tbl then SOME(source_tableEntry tbl i) else NONE)=SOME entry` THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_FULL_PROJECTION_NAMES = prove
 (`!fe. source_fullTablesWF fe /\ source_fullTableCtors fe ==>
   source_projectionNames(source_flattenEnv fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_PROJECTION_NAMES] THEN
  MAP_EVERY X_GEN_TAC [`sn:kname`;`i:num`;`entry:proj_entry`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fullFindProj fe sn i=SOME entry` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FULL_PROJECTION_REFINEMENT];ALL_TAC] THEN
  MP_TAC(SPECL[`fe:source_full_env`;`sn:kname`;`i:num`;`entry:proj_entry`]SOURCE_FULL_PROJECTION_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `tbl:source_proj_table`STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`fe:source_full_env`;`sn:kname`;`tbl:source_proj_table`]SOURCE_FULL_TABLE_LOOKUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_FLATTEN_FIND;SOURCE_TABLE_ENTRY;SOURCE_PE_CTOR] THEN
  ASM_MESON_TAC[SOURCE_FULL_TABLE_CTORS;ALL_MEM]);;
let SOURCE_FULL_EMPTY_TABLE_CTORS = prove
 (`source_fullTableCtors source_fullEmpty`,
  REWRITE_TAC[SOURCE_FULL_TABLE_CTORS;SOURCE_FULL_EMPTY;SOURCE_FULL_TABLES;ALL]);;
let SOURCE_FULL_SAME_TABLE_CTORS = prove
 (`!fe out. source_fullTableCtors fe /\ source_fullTables out=source_fullTables fe /\
   source_presentGrowth(source_flattenEnv fe)(source_flattenEnv out) ==> source_fullTableCtors out`,
  REWRITE_TAC[SOURCE_FULL_TABLE_CTORS;SOURCE_PRESENT_GROWTH;SOURCE_FLATTEN_FIND;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_STRUCT_TABLE_CTORS = prove
 (`!t c lps np nf sort guards cv fe out. source_fullTableCtors fe /\ ~(source_fullFind fe c=NONE) /\
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==> source_fullTableCtors out`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FULL_TABLE_CTORS;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;ALL;SOURCE_TABLE_CTOR] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_FULL_TABLE_CTORS;SOURCE_FULL_FIND]) THEN ASM_REWRITE_TAC[]);;
let source_table_names_theorems = [
 "SOURCE_FULL_TABLE_LOOKUP",SOURCE_FULL_TABLE_LOOKUP;
 "SOURCE_FULL_PROJECTION_LOOKUP",SOURCE_FULL_PROJECTION_LOOKUP;
 "SOURCE_FULL_PROJECTION_NAMES",SOURCE_FULL_PROJECTION_NAMES;
 "SOURCE_FULL_EMPTY_TABLE_CTORS",SOURCE_FULL_EMPTY_TABLE_CTORS;
 "SOURCE_FULL_SAME_TABLE_CTORS",SOURCE_FULL_SAME_TABLE_CTORS;
 "SOURCE_STRUCT_TABLE_CTORS",SOURCE_STRUCT_TABLE_CTORS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE NAMES VERIFIED] %s\n%!" name)source_table_names_theorems;;
