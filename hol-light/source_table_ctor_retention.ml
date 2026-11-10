(* Constructor presence is derived before actual generated-table installation. *)
open Con_leche;;
open Source_inference;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_rec_store;;
open Source_table_records;;
open Source_block_pass_records;;
open Source_block_pass;;
open Source_block_tail;;
open Source_block_retention;;
open Source_table_names;;
open Source_table_ctor_presence;;
let SOURCE_FULL_SET_TABLE_CTORS = prove
 (`!fe env. source_fullTableCtors fe /\ source_presentGrowth(source_flattenEnv fe)env ==>
   source_fullTableCtors(source_fullSetConsts(env_consts env)fe)`,
  REWRITE_TAC[SOURCE_FULL_TABLE_CTORS;SOURCE_PRESENT_GROWTH;SOURCE_FLATTEN_FIND;SOURCE_FULL_SET_CONSTS;
   SOURCE_FULL_TABLES;SOURCE_FULL_FIND;SOURCE_FULL_CONSTS;ENV_FIND;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_BLOCK_PASS_TABLE_CTORS = prove
 (`!r fe p isRec q. source_fullTableCtors fe /\ source_checkBlockPass r fe p isRec=INR q ==>
   source_fullTableCtors(source_passEnv q)`,
  MESON_TAC[SOURCE_FULL_SAME_TABLE_CTORS;SOURCE_BLOCK_PASS_TABLES;SOURCE_BLOCK_PASS_PRESENT]);;
let SOURCE_BLOCK_RECS_CTORS_RESOLVED = prove
 (`!css np env find p i out. ALL(ALL(\c.
   ~(Env_find(source_consBlockRecsT find p i out(source_consBlockCtors np css env))(cv_name(FST c))=NONE)))css`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`np:num`;`env:kenv`]SOURCE_BLOCK_CTORS_RESOLVED) THEN
  MP_TAC(SPECL[`out:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;`p:source_block_shape`;`i:num`;
   `source_consBlockCtors np css env`]SOURCE_BLOCK_RECS_PRESENT) THEN
  REWRITE_TAC[SOURCE_PRESENT_GROWTH;GSYM ALL_MEM] THEN MESON_TAC[]);;
let SOURCE_BLOCK_TAIL_TABLE_CTORS = prove
 (`!r block q result. source_fullTableCtors(source_passEnv q) /\ source_checkBlockTail r block q=INR result ==>
   source_fullTableCtors result`,
  REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTableCtors(source_fullSetConsts
   (env_consts(source_consBlockRecsT(Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))
    (source_passShape q)0 out(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))))
   (source_passEnv q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FULL_SET_TABLE_CTORS THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[SOURCE_PRESENT_TRANS;SOURCE_BLOCK_CTORS_PRESENT;SOURCE_BLOCK_RECS_PRESENT];ALL_TAC] THEN
  MP_TAC(SPECL[
   `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
   `source_passShape q`;
   `source_fullSetConsts(env_consts(source_consBlockRecsT(Env_find(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))))
    (source_passShape q)0 out(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))))(source_passEnv q)`;
   `result:source_full_env`]SOURCE_BLOCK_TABLES_CTORS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SOURCE_FULL_FIND;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS;GSYM ENV_FIND] THEN
  MATCH_MP_TAC SOURCE_TABLE_ARGS_RESOLVED THEN MATCH_ACCEPT_TAC SOURCE_BLOCK_RECS_CTORS_RESOLVED);;
let SOURCE_CHECK_BLOCK_TABLE_CTORS = prove
 (`!r fe block p result. source_fullTableCtors fe /\ source_checkBlock r fe block p=INR result ==>
   source_fullTableCtors result`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `source_fullTableCtors(source_passEnv q)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`source_blockRawRec p`;`q:source_block_pass`]SOURCE_BLOCK_PASS_TABLE_CTORS) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL[`r:source_calls`;`block:constant_info list`;`q:source_block_pass`;`result:source_full_env`]SOURCE_BLOCK_TAIL_TABLE_CTORS) THEN ASM_REWRITE_TAC[]]);;
let source_table_ctor_retention_theorems = [
 "SOURCE_FULL_SET_TABLE_CTORS",SOURCE_FULL_SET_TABLE_CTORS;
 "SOURCE_BLOCK_PASS_TABLE_CTORS",SOURCE_BLOCK_PASS_TABLE_CTORS;
 "SOURCE_BLOCK_RECS_CTORS_RESOLVED",SOURCE_BLOCK_RECS_CTORS_RESOLVED;
 "SOURCE_BLOCK_TAIL_TABLE_CTORS",SOURCE_BLOCK_TAIL_TABLE_CTORS;
 "SOURCE_CHECK_BLOCK_TABLE_CTORS",SOURCE_CHECK_BLOCK_TABLE_CTORS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE TABLE CTOR RETENTION VERIFIED] %s\n%!" name)source_table_ctor_retention_theorems;;
