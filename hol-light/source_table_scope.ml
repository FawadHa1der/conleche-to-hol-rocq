(* The actual table installer checks the scope needed by projection inference.
   This invariant includes empty tables and is independent of table lookup order. *)
open Con_leche;;
open Source_syntax;;
open Source_inference;;
open Source_defeq_body;;
open Source_nest_context;;
open Source_table_records;;
open Source_table_flatten;;
open Source_projection_install;;
open Source_block_table_invariant;;
open Source_projection_frames;;
let SOURCE_TABLE_SCOPED = new_definition
 `source_tableScoped tbl <=> !i. i<source_tableNumFields tbl ==>
   source_fvarRange(source_getDefault(source_tableBodies tbl)i(EBVar 0))=0 /\
   source_bvarBound(source_getDefault(source_tableBodies tbl)i(EBVar 0))<=source_tableNumParams tbl+1`;;
let SOURCE_FULL_TABLES_SCOPED = new_definition
 `source_fullTablesScoped fe <=> ALL source_tableScoped(source_fullTables fe)`;;
let SOURCE_LEGACY_BOUND = prove
 (`!e k. looseBVarsBounded k e ==> source_bvarBound e<=k`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[looseBVarsBounded;SOURCE_BVARBOUND;UC_MAX_LE;SOURCE_PRE_LE;LE_0] THEN
  MESON_TAC[LE_SUC_LT]);;
let SOURCE_GET_DEFAULT_ALL = prove
 (`!xs P i fallback. ALL P(xs:A list) /\ i<LENGTH xs ==> P(source_getDefault xs i fallback)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_GET_DEFAULT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ALL_EL]);;
let SOURCE_TABLE_SCOPED_ENTRIES = prove
 (`!tbl. source_tableScoped tbl ==>
   ALL(\entry. source_fvarRange(source_pe_body entry)=0 /\
    source_bvarBound(source_pe_body entry)<=source_pe_numparams entry+1)(source_tableEntries tbl)`,
  REWRITE_TAC[SOURCE_TABLE_SCOPED;SOURCE_TABLE_ENTRIES;ALL_MAP] THEN
  REWRITE_TAC[GSYM ALL_MEM;o_THM;SOURCE_TABLE_ENTRY;SOURCE_PE_BODY;SOURCE_PE_NUMPARAMS;SOURCE_INDEX_RANGE_MEM] THEN MESON_TAC[]);;
let SOURCE_FIND_PROJ_ALL = prove
 (`!entries P sn i entry. ALL P(entries:proj_entry list) /\ find_proj entries sn i=SOME entry ==> P entry`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL;find_proj;distinctness "option"] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN ASM_MESON_TAC[]);;
let SOURCE_FLATTEN_SCOPED_ENTRIES = prove
 (`!tables. ALL source_tableScoped tables ==>
   ALL(\entry. source_fvarRange(source_pe_body entry)=0 /\
    source_bvarBound(source_pe_body entry)<=source_pe_numparams entry+1)(source_flattenTables tables)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_TABLES;MAP;SOURCE_FLAT;ALL];
    REWRITE_TAC[ALL;SOURCE_FLATTEN_TABLES_CONS;ALL_APPEND] THEN ASM_MESON_TAC[SOURCE_TABLE_SCOPED_ENTRIES]]);;
let SOURCE_FULL_PROJECTION_SCOPED = prove
 (`!fe. source_fullTablesScoped fe ==> source_projectionScoped(source_flattenEnv fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_SCOPED;SOURCE_PROJECTION_SCOPED;SOURCE_FLATTEN_ENV;ENV_FINDPROJ;env_tables] THEN
  MESON_TAC[SOURCE_FLATTEN_SCOPED_ENTRIES;SOURCE_FIND_PROJ_ALL]);;
let SOURCE_FULL_EMPTY_TABLES_SCOPED = prove
 (`source_fullTablesScoped source_fullEmpty`,
  REWRITE_TAC[SOURCE_FULL_TABLES_SCOPED;SOURCE_FULL_EMPTY;SOURCE_FULL_TABLES;ALL]);;
let SOURCE_FULL_CONSTS_TABLES_SCOPED = prove
 (`(!fe ci. source_fullTablesScoped(source_fullAddConst ci fe) <=> source_fullTablesScoped fe) /\
   (!fe cs. source_fullTablesScoped(source_fullSetConsts cs fe) <=> source_fullTablesScoped fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLES_SCOPED;SOURCE_FULL_ADD_CONST;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_STRUCT_TABLE_SCOPED = prove
 (`!t c lps np nf sort guards cv fe out. source_fullTablesScoped fe /\
   source_checkStructProjTable t c lps np nf sort guards cv fe=INR out ==> source_fullTablesScoped out`,
  REWRITE_TAC[SOURCE_STRUCT_PROJ_TABLE_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_FULL_TABLES_SCOPED;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_TABLES;ALL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_TABLE_SCOPED;SOURCE_TABLE_NUMFIELDS;SOURCE_TABLE_BODIES;SOURCE_TABLE_NUMPARAMS] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL[`bodies:kexpr list`;`\body. ~source_hasFvar body /\ source_exprParams lps body /\ source_constsResolve(source_flattenEnv fe)body /\ looseBVarsBounded(np+1)body`;
     `i:num`;`EBVar 0`]SOURCE_GET_DEFAULT_ALL) THEN ASM_REWRITE_TAC[SOURCE_HAS_FVAR] THEN MESON_TAC[SOURCE_LEGACY_BOUND];
    ASM_MESON_TAC[SOURCE_FULL_TABLES_SCOPED]]);;
let SOURCE_BLOCK_TABLES_SCOPED = prove
 (`!entries p fe out. source_fullTablesScoped fe /\ source_checkBlockTables p entries fe=INR out ==>
   source_fullTablesScoped out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[];
    SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,`h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_TABLE_SCOPED]]);;
let source_table_scope_theorems = [
 "SOURCE_LEGACY_BOUND",SOURCE_LEGACY_BOUND;
 "SOURCE_GET_DEFAULT_ALL",SOURCE_GET_DEFAULT_ALL;
 "SOURCE_TABLE_SCOPED_ENTRIES",SOURCE_TABLE_SCOPED_ENTRIES;
 "SOURCE_FIND_PROJ_ALL",SOURCE_FIND_PROJ_ALL;
 "SOURCE_FLATTEN_SCOPED_ENTRIES",SOURCE_FLATTEN_SCOPED_ENTRIES;
 "SOURCE_FULL_PROJECTION_SCOPED",SOURCE_FULL_PROJECTION_SCOPED;
 "SOURCE_FULL_EMPTY_TABLES_SCOPED",SOURCE_FULL_EMPTY_TABLES_SCOPED;
 "SOURCE_FULL_CONSTS_TABLES_SCOPED",SOURCE_FULL_CONSTS_TABLES_SCOPED;
 "SOURCE_STRUCT_TABLE_SCOPED",SOURCE_STRUCT_TABLE_SCOPED;
 "SOURCE_BLOCK_TABLES_SCOPED",SOURCE_BLOCK_TABLES_SCOPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE SCOPE VERIFIED] %s\n%!" name)source_table_scope_theorems;;
