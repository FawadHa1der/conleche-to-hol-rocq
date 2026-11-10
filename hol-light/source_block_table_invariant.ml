(* Whole-table invariant through every structure-like member in a block. *)
open Con_leche;;
open Source_inference;;
open Source_block_shape;;
open Source_table_records;;
open Source_projection_syntax;;
open Source_projection_install;;
open Source_table_invariant;;
let SOURCE_TABLE_STEP = new_definition
 `source_tableStep p ms ctors sortss fe=match ctors,sortss with [(cv,nf)],[sorts] ->
    if source_ms_nIdx ms=0 then
     source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
      (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe
    else INR fe | _ -> INR fe`;;
let SOURCE_BLOCK_TABLES_STEP = prove
 (`!p ms ctors sortss rest fe. source_checkBlockTables p(CONS(ms,ctors,sortss)rest)fe=
   source_bind(source_tableStep p ms ctors sortss fe)(source_checkBlockTables p rest)`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;SOURCE_TABLE_STEP;FST;SND]);;
let SOURCE_TABLE_STEP_EFFECT = prove
 (`!ctors sortss p ms fe out. source_tableStep p ms ctors sortss fe=INR out ==>
   out=fe \/ ?cv nf sorts.
    source_checkStructProjTable(cv_name(source_ms_cvT ms))(cv_name cv)(source_blockLps p)(source_bs_nP p)nf(source_bs_resSort p)
     (source_structProjGuards(cv_type cv)(source_bs_nP p)nf sorts)cv fe=INR out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:constant_val#num`(cases "prod")) THEN
  STRUCT_CASES_TAC(ISPEC `t:(constant_val#num)list`(cases "list")) THENL
   [ALL_TAC;
    REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[]] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_STEP;injectivity "sum"] THEN MESON_TAC[];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t':(klevel list)list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_TABLE_STEP] THEN REPEAT GEN_TAC THENL
   [TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[];
    REWRITE_TAC[injectivity "sum"] THEN MESON_TAC[]]);;
let SOURCE_TABLE_STEP_WF = prove
 (`!ctors sortss p ms fe out. source_fullTablesWF fe /\ source_tableStep p ms ctors sortss fe=INR out ==>
   source_fullTablesWF out /\ source_fullConsts out=source_fullConsts fe`,
  MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_PROJ_TABLE_WF;SOURCE_STRUCT_PROJ_TABLE_CONSTANTS]);;
let SOURCE_BLOCK_TABLES_WF = prove
 (`!entries p fe out. source_fullTablesWF fe /\ source_checkBlockTables p entries fe=INR out ==>
   source_fullTablesWF out /\ source_fullConsts out=source_fullConsts fe`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];
    SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,`h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_TABLE_STEP_WF]]);;
let source_block_table_invariant_theorems = [
 "SOURCE_BLOCK_TABLES_STEP",SOURCE_BLOCK_TABLES_STEP;
 "SOURCE_TABLE_STEP_EFFECT",SOURCE_TABLE_STEP_EFFECT;
 "SOURCE_TABLE_STEP_WF",SOURCE_TABLE_STEP_WF;
 "SOURCE_BLOCK_TABLES_WF",SOURCE_BLOCK_TABLES_WF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK TABLE INVARIANT VERIFIED] %s\n%!" name)source_block_table_invariant_theorems;;
