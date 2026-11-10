(* Uniform former, constructor, class and positivity pass with whole-table state. *)
open Con_leche;;
open Source_inference;;
open Source_block_shape;;
open Source_block_formers;;
open Source_block_constructors;;
open Source_nest_records;;
open Source_nest_context;;
open Source_nest_root;;
open Source_class_targets;;
open Source_table_records;;
open Source_block_pass_records;;
let SOURCE_CHECK_BLOCK_PASS = new_definition
 `source_checkBlockPass r fe p isRec=
   source_bind(source_checkBlockInds r(source_flattenEnv fe)p isRec)(\ind.
   let fe1=source_fullSetConsts(env_consts(FST ind))fe in let env1=source_flattenEnv fe1 in
   let cvs=FST(SND ind) in let p1=SND(SND ind) in
   source_bind(source_checkBlockCtors r env1 env1 p1(source_zip(source_bs_members p1)cvs))(\cs.
   source_bind(source_blockNestCtx p1 cvs(Env_find env1))(\q.
   let ctx=FST q in let holes=SND q in
   source_bind(source_checkBlockClasses r env1 p1(source_ctxParams ctx)(FST cs))(\cls.
   source_bind(source_checkBlockPositivity r env1(Env_find env1)p1 cvs(FST cs))(\pos.
   source_bind(source_nestSeeds r env1 ctx(source_classSeeds ctx holes(SND cls))(SND(SND pos)))(\st.
    INR(SourceBlockPass fe1 cvs p1(FST cs)(SND cs)(FST pos)(FST(SND pos))(source_ctxParams ctx)
      (FST cls)(SND cls)(source_stateCtorNfs st))))))))`;;
let SOURCE_BLOCK_PASS_TABLES = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   source_fullTables(source_passEnv q)=source_fullTables fe`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_ENV;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES]);;
let SOURCE_BLOCK_PASS_FORMERS = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?env1. source_checkBlockInds r(source_flattenEnv fe)p isRec=INR(env1,source_passFormers q,source_passShape q) /\
    source_fullConsts(source_passEnv q)=env_consts env1`,
  REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;LET_DEF;LET_END_DEF;SOURCE_BIND_SUCCESS;injectivity "sum"] THEN
  REPEAT STRIP_TAC THEN POP_ASSUM(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[SOURCE_PASS_FORMERS;SOURCE_PASS_SHAPE;SOURCE_PASS_ENV;SOURCE_FULL_SET_CONSTS;SOURCE_FULL_CONSTS] THEN
  EXISTS_TAC `FST(x:kenv#constant_val list#source_block_shape)` THEN ASM_REWRITE_TAC[PAIR]);;
let source_block_pass_theorems = [
 "SOURCE_BLOCK_PASS_TABLES",SOURCE_BLOCK_PASS_TABLES;
 "SOURCE_BLOCK_PASS_FORMERS",SOURCE_BLOCK_PASS_FORMERS];;
let ()=List.iter(fun(name,th) -> if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE BLOCK PASS VERIFIED] %s\n%!" name)source_block_pass_theorems;;
