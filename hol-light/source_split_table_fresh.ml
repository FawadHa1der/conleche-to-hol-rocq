(* The table names installed by an accepted block are its actual checked
   former names. This includes recursive, Prop-erased and nullary tables. *)
open Con_leche;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_block_shape;;
open Source_block_formers;;
open Source_block_pass;;
open Source_block_tail;;
open Source_block_table_invariant;;
open Source_projection_install;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_split_install;;
let SOURCE_SPLIT_TABLE_TAIL = new_definition
 `source_splitTableTail base before after <=> ?added.
   source_fullTables after=APPEND added(source_fullTables before) /\
   ALL(\tbl. source_fullFind base(source_tableStruct tbl)=NONE)added`;;
let SOURCE_SPLIT_TABLE_TAIL_SAME = prove
 (`!base before after. source_fullTables after=source_fullTables before ==>
   source_splitTableTail base before after`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SPLIT_TABLE_TAIL] THEN
  EXISTS_TAC `[]:source_proj_table list` THEN ASM_REWRITE_TAC[APPEND;ALL]);;
let SOURCE_SPLIT_TABLE_TAIL_ADD = prove
 (`!base fe tbl. source_fullFind base(source_tableStruct tbl)=NONE ==>
   source_splitTableTail base fe(source_fullAddTable tbl fe)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_SPLIT_TABLE_TAIL] THEN
  EXISTS_TAC `[tbl:source_proj_table]` THEN
  ASM_REWRITE_TAC[APPEND;ALL;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_TABLES]);;
let SOURCE_SPLIT_TABLE_TAIL_TRANS = prove
 (`!base a b c. source_splitTableTail base a b /\ source_splitTableTail base b c ==>
   source_splitTableTail base a c`,
  REWRITE_TAC[SOURCE_SPLIT_TABLE_TAIL] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[APPEND_ASSOC;ALL_APPEND]);;
let SOURCE_SPLIT_TELES_FRESH = prove
 (`!members r env np qs. source_checkBlockTeles r env np members=INR qs ==>
   ALL(\ms. Env_find env(cv_name(source_ms_cvT ms))=NONE)members`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TELES;SOURCE_BIND_SUCCESS;ALL] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_TELE_RUN;SOURCE_CHECK_CONSTANT_RUN]);;
let SOURCE_SPLIT_INDS_FRESH = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,(cvs,p1)) ==>
   ALL(\ms. Env_find env(cv_name(source_ms_cvT ms))=NONE)(source_bs_members p1)`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_WITH_SORT;SOURCE_BS_MEMBERS;ALL] THEN
  ASM_MESON_TAC[SOURCE_BLOCK_TELE_RUN;SOURCE_CHECK_CONSTANT_RUN;SOURCE_SPLIT_TELES_FRESH]);;
let SOURCE_SPLIT_PASS_FRESH = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ALL(\ms. source_fullFind fe(cv_name(source_ms_cvT ms))=NONE)(source_bs_members(source_passShape q))`,
  REWRITE_TAC[GSYM SOURCE_FLATTEN_FIND] THEN
  MESON_TAC[SOURCE_BLOCK_PASS_FORMERS;SOURCE_SPLIT_INDS_FRESH]);;
let SOURCE_SPLIT_ZIP_FRESH = prove
 (`!xs:A list. !ys:B list. !P. ALL P xs ==> ALL(\entry. P(FST entry))(source_zip xs ys)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_ZIP;ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ys:B list`(cases "list")) THEN
  ASM_SIMP_TAC[SOURCE_ZIP;ALL;FST]);;
let SOURCE_SPLIT_TABLE_STEP_FRESH = prove
 (`!ctors sorts base p ms fe out.
   source_fullFind base(cv_name(source_ms_cvT ms))=NONE /\
   source_tableStep p ms ctors sorts fe=INR out ==>
   source_splitTableTail base fe out`,
  MESON_TAC[SOURCE_TABLE_STEP_EFFECT;SOURCE_STRUCT_PROJ_TABLE_RUN;
    SOURCE_SPLIT_TABLE_TAIL_SAME;SOURCE_SPLIT_TABLE_TAIL_ADD;SOURCE_TABLE_STRUCT]);;
let SOURCE_SPLIT_TABLES_FRESH = prove
 (`!entries base p fe out.
   ALL(\entry. source_fullFind base(cv_name(source_ms_cvT(FST entry)))=NONE)entries /\
   source_checkBlockTables p entries fe=INR out ==>
   source_splitTableTail base fe out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CHECK_BLOCK_TABLES;injectivity "sum"] THEN MESON_TAC[SOURCE_SPLIT_TABLE_TAIL_SAME];ALL_TAC] THEN
  SPEC_TAC(`h:source_member_shape#(constant_val#num)list#(klevel list)list`,
    `h:source_member_shape#(constant_val#num)list#(klevel list)list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_BLOCK_TABLES_STEP;SOURCE_BIND_SUCCESS;ALL;FST] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_TABLE_STEP_FRESH;SOURCE_SPLIT_TABLE_TAIL_TRANS]);;
let SOURCE_SPLIT_BLOCK_TABLE_FRESH = prove
 (`!r fe block p out. source_checkBlock r fe block p=INR out ==>
   source_splitTableTail fe fe out`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\ms. source_fullFind fe(cv_name(source_ms_cvT ms))=NONE)
    (source_bs_members(source_passShape q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_PASS_FRESH];ALL_TAC] THEN
  UNDISCH_TAC `source_checkBlockTail r block q=INR out` THEN
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_TABLE_TAIL] THEN
  ASM_MESON_TAC[SOURCE_SPLIT_TABLES_FRESH;SOURCE_SPLIT_ZIP_FRESH;SOURCE_SPLIT_TABLE_TAIL;
    SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES;SOURCE_BLOCK_PASS_TABLES]);;
let SOURCE_SPLIT_INDUCTIVE_TABLE_FRESH = prove
 (`!r fe block np out. source_checkFullInductive r fe block np=INR out ==>
   source_splitTableTail fe fe out`,
  REWRITE_TAC[SOURCE_FULL_INDUCTIVE_RUN] THEN
  MESON_TAC[SOURCE_SPLIT_BLOCK_TABLE_FRESH;SOURCE_FULL_LIFT_TABLES;SOURCE_SPLIT_TABLE_TAIL_SAME]);;
let SOURCE_SPLIT_DECL_TABLE_FRESH = prove
 (`!decl r pins fe out. source_checkFullDecl r pins fe decl=INR out ==>
   source_splitTableTail fe fe out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CHECK_FULL_DECL] THEN
  MESON_TAC[SOURCE_SPLIT_INDUCTIVE_TABLE_FRESH;SOURCE_FULL_LIFT_TABLES;SOURCE_SPLIT_TABLE_TAIL_SAME]);;
let SOURCE_SPLIT_INSTALL_TABLE_FRESH = prove
 (`!decl r pins i fe pend out pend'.
   source_splitInstallStep r pins i fe pend decl=INR(out,pend') ==>
   source_splitTableTail fe fe out`,
  MATCH_MP_TAC declaration_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_SPLIT_INSTALL_STEP] THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_SPLIT_DECL_TABLE_FRESH;SOURCE_SPLIT_TABLE_TAIL_SAME;
    SOURCE_FULL_ADD_CONST;SOURCE_FULL_TABLES]);;
let source_split_table_fresh_theorems=[
 "SOURCE_SPLIT_TABLE_TAIL_SAME",SOURCE_SPLIT_TABLE_TAIL_SAME;
 "SOURCE_SPLIT_TABLE_TAIL_ADD",SOURCE_SPLIT_TABLE_TAIL_ADD;
 "SOURCE_SPLIT_TABLE_TAIL_TRANS",SOURCE_SPLIT_TABLE_TAIL_TRANS;
 "SOURCE_SPLIT_TELES_FRESH",SOURCE_SPLIT_TELES_FRESH;
 "SOURCE_SPLIT_INDS_FRESH",SOURCE_SPLIT_INDS_FRESH;
 "SOURCE_SPLIT_PASS_FRESH",SOURCE_SPLIT_PASS_FRESH;
 "SOURCE_SPLIT_ZIP_FRESH",SOURCE_SPLIT_ZIP_FRESH;
 "SOURCE_SPLIT_TABLE_STEP_FRESH",SOURCE_SPLIT_TABLE_STEP_FRESH;
 "SOURCE_SPLIT_TABLES_FRESH",SOURCE_SPLIT_TABLES_FRESH;
 "SOURCE_SPLIT_BLOCK_TABLE_FRESH",SOURCE_SPLIT_BLOCK_TABLE_FRESH;
 "SOURCE_SPLIT_INDUCTIVE_TABLE_FRESH",SOURCE_SPLIT_INDUCTIVE_TABLE_FRESH;
 "SOURCE_SPLIT_DECL_TABLE_FRESH",SOURCE_SPLIT_DECL_TABLE_FRESH;
 "SOURCE_SPLIT_INSTALL_TABLE_FRESH",SOURCE_SPLIT_INSTALL_TABLE_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT FRESH TABLES VERIFIED] %s\n%!" name)source_split_table_fresh_theorems;;
