(* Root derivations and all their constructor records can be retained
   across the later seed pass without changing the extracted forests. *)
open Con_leche;;
open Source_nest_root;;
open Source_positivity_instantiated_root;;
open Source_positivity_instantiated_cache;;
open Source_positivity_recorded_state;;
open Source_positivity_recorded_frames;;
let SOURCE_POS_INST_ROOT_RECORDS = new_definition
 `source_posInstRootRecords r env ctx holes css tbl <=>
   ?forests. ALL2(\cs ts. source_posInstDeriv r env ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)css forests /\
    source_posTreeRecords r env ctx tbl(source_flat forests) /\
    ALL(source_posCtorRecords r env ctx tbl[](source_hiAt ctx 0)
      (MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes)css`;;
let SOURCE_POS_INST_ROOT_RECORDS_MONO = prove
 (`!r env ctx holes css tbl tbl'.
   (!nf. MEM nf tbl ==> MEM nf tbl') /\ source_posInstRootRecords r env ctx holes css tbl ==>
   source_posInstRootRecords r env ctx holes css tbl'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_POS_INST_ROOT_RECORDS] THEN STRIP_TAC THEN
  EXISTS_TAC `forests:(source_pos_tree list)list` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_POS_TREE_RECORDS_MONO];
    REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_POS_CTOR_RECORDS_MONO]]);;
let SOURCE_BLOCK_POSITIVITY_INST_ROOT_RECORDS = prove
 (`!r env find p cvs css kinds normals st ctx holes.
   source_checkBlockPositivity r env find p cvs css=INR(kinds,(normals,st)) /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   source_posInstRecordedCache r env ctx st /\
   source_posInstRootRecords r env ctx holes css(source_stateCtorNfs st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`find:kname->constant_info option`;`p:source_block_shape`;`cvs:constant_val list`;
    `css:((constant_val#num)list)list`;`kinds:((source_nest_kind list)list)list`;`normals:(kexpr list)list`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`holes:kexpr list`;
    `css:((constant_val#num)list)list`;
    `(outs:((source_nest_kind list#kexpr)list)list,st:source_nest_state)`]
    SOURCE_POS_INST_EMPTY_ROOT) THEN
  ASM_REWRITE_TAC[SND;SOURCE_POS_INST_ROOT_RECORDS;SOURCE_POS_NODES_IN] THEN MESON_TAC[]);;
let source_positivity_instantiated_root_records_theorems=[
 "SOURCE_POS_INST_ROOT_RECORDS_MONO",SOURCE_POS_INST_ROOT_RECORDS_MONO;
 "SOURCE_BLOCK_POSITIVITY_INST_ROOT_RECORDS",SOURCE_BLOCK_POSITIVITY_INST_ROOT_RECORDS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY INSTANTIATED ROOT RECORDS VERIFIED] %s\n%!" name)source_positivity_instantiated_root_records_theorems;;
