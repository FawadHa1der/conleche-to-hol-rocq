(* Constant presence through the full block, preserving prior whole tables. *)
open Con_leche;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_block_formers;;
open Source_rec_store;;
open Source_table_records;;
open Source_table_flatten;;
open Source_table_invariant;;
open Source_full_dispatch;;
open Source_block_pass_records;;
open Source_block_pass;;
open Source_block_tail;;
open Source_block_table_invariant;;
let SOURCE_PRESENT_GROWTH = new_definition
 `source_presentGrowth env out <=> !n. ~(Env_find env n=NONE) ==> ~(Env_find out n=NONE)`;;
let SOURCE_PRESENT_REFL = prove
 (`!env. source_presentGrowth env env`,REWRITE_TAC[SOURCE_PRESENT_GROWTH]);;
let SOURCE_PRESENT_TRANS = prove
 (`!a b c. source_presentGrowth a b /\ source_presentGrowth b c ==> source_presentGrowth a c`,
  REWRITE_TAC[SOURCE_PRESENT_GROWTH] THEN MESON_TAC[]);;
let SOURCE_PRESENT_CONS = prove
 (`!env ci. source_presentGrowth env(MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PRESENT_GROWTH;ENV_FIND;env_consts;find_const] THEN
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[distinctness "option"]);;
let SOURCE_INDS_PRESENT = prove
 (`!cvs p isRec i env. source_presentGrowth env(source_consBlockInds p isRec cvs i env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_INDS;SOURCE_PRESENT_REFL] THEN
  ASM_MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_PRESENT_CONS]);;
let SOURCE_SUM_CTORS_PRESENT = prove
 (`!cs np env. source_presentGrowth env(source_consSumCtors np cs env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_SUM_CTORS;SOURCE_PRESENT_REFL] THEN
  ASM_MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_PRESENT_CONS]);;
let SOURCE_BLOCK_CTORS_PRESENT = prove
 (`!cs np env. source_presentGrowth env(source_consBlockCtors np cs env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS;SOURCE_PRESENT_REFL] THEN
  ASM_MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_SUM_CTORS_PRESENT]);;
let SOURCE_BLOCK_RECS_PRESENT = prove
 (`!out find p i env. source_presentGrowth env(source_consBlockRecsT find p i out env)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_CONS_BLOCK_RECS_T;SOURCE_PRESENT_REFL] THEN
  ASM_MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_PRESENT_CONS]);;
let SOURCE_CHECK_INDS_PRESENT = prove
 (`!r env p isRec env1 cvs p1. source_checkBlockInds r env p isRec=INR(env1,cvs,p1) ==>
   source_presentGrowth env env1`,
  REWRITE_TAC[SOURCE_BLOCK_INDS_RUN] THEN MESON_TAC[SOURCE_INDS_PRESENT]);;
let SOURCE_FULL_SET_RESULT_WF = prove
 (`!fe env. source_fullTablesWF fe /\ source_presentGrowth(source_flattenEnv fe)env ==>
   source_fullTablesWF(source_fullSetConsts(env_consts env)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_FULL_SET_CONSTS_TABLES_WF THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_presentGrowth(source_flattenEnv fe)env` THEN
  REWRITE_TAC[SOURCE_PRESENT_GROWTH;SOURCE_FLATTEN_FIND;ENV_FIND]);;
let SOURCE_FULL_SAME_TABLES_WF = prove
 (`!fe next. source_fullTablesWF fe /\ source_fullTables next=source_fullTables fe /\
   source_presentGrowth(source_flattenEnv fe)(source_flattenEnv next) ==> source_fullTablesWF next`,
  REWRITE_TAC[SOURCE_FULL_TABLES_WF;SOURCE_PRESENT_GROWTH;SOURCE_FLATTEN_FIND;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_BLOCK_PASS_PRESENT = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_presentGrowth(source_flattenEnv fe)(source_flattenEnv(source_passEnv q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_FORMERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `env1:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`p:source_block_shape`;`isRec:bool`;`env1:kenv`;
    `source_passFormers q`;`source_passShape q`]SOURCE_CHECK_INDS_PRESENT) THEN
  ASM_REWRITE_TAC[SOURCE_PRESENT_GROWTH;SOURCE_FLATTEN_FIND;SOURCE_FULL_FIND;ENV_FIND]);;
let SOURCE_BLOCK_PASS_WF = prove
 (`!r fe p isRec q. source_fullTablesWF fe /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_fullTablesWF(source_passEnv q)`,
  MESON_TAC[SOURCE_FULL_SAME_TABLES_WF;SOURCE_BLOCK_PASS_PRESENT;SOURCE_BLOCK_PASS_TABLES]);;
let SOURCE_BLOCK_TAIL_WF = prove
 (`!r block q result. source_fullTablesWF(source_passEnv q) /\ source_checkBlockTail r block q=INR result ==>
   source_fullTablesWF result`,
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesWF(source_fullSetConsts
   (env_consts(source_consBlockRecsT(Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))
    (source_passShape q)0 out(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))))
   (source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_SET_RESULT_WF THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_BLOCK_CTORS_PRESENT;SOURCE_BLOCK_RECS_PRESENT];
    ASM_MESON_TAC[SOURCE_BLOCK_TABLES_WF]]);;
let SOURCE_CHECK_BLOCK_WF = prove
 (`!r fe block p result. source_fullTablesWF fe /\ source_checkBlock r fe block p=INR result ==>
   source_fullTablesWF result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTablesWF(source_passEnv q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_WF) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_WF) THEN ASM_REWRITE_TAC[]]);;
let source_block_retention_theorems = [
 "SOURCE_PRESENT_REFL",SOURCE_PRESENT_REFL;
 "SOURCE_PRESENT_TRANS",SOURCE_PRESENT_TRANS;
 "SOURCE_PRESENT_CONS",SOURCE_PRESENT_CONS;
 "SOURCE_INDS_PRESENT",SOURCE_INDS_PRESENT;
 "SOURCE_SUM_CTORS_PRESENT",SOURCE_SUM_CTORS_PRESENT;
 "SOURCE_BLOCK_CTORS_PRESENT",SOURCE_BLOCK_CTORS_PRESENT;
 "SOURCE_BLOCK_RECS_PRESENT",SOURCE_BLOCK_RECS_PRESENT;
 "SOURCE_CHECK_INDS_PRESENT",SOURCE_CHECK_INDS_PRESENT;
 "SOURCE_FULL_SET_RESULT_WF",SOURCE_FULL_SET_RESULT_WF;
 "SOURCE_FULL_SAME_TABLES_WF",SOURCE_FULL_SAME_TABLES_WF;
 "SOURCE_BLOCK_PASS_PRESENT",SOURCE_BLOCK_PASS_PRESENT;
 "SOURCE_BLOCK_PASS_WF",SOURCE_BLOCK_PASS_WF;
 "SOURCE_BLOCK_TAIL_WF",SOURCE_BLOCK_TAIL_WF;
 "SOURCE_CHECK_BLOCK_WF",SOURCE_CHECK_BLOCK_WF];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK RETENTION VERIFIED] %s\n%!" name)source_block_retention_theorems;;
