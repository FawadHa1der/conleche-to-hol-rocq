(* Every retained entry of a successful actual block pass has a concrete
   crest/inference/sort/field execution witness, including later seeds. *)
open Con_leche;;
open Source_nf_root_execution;;
open Source_block_seed_run;;
open Source_nest_root;;
let SOURCE_BLOCK_POSITIVITY_EXECUTED = prove
 (`!r env find p cvs css kinds normals st ctx holes.
   source_checkBlockPositivity r env find p cvs css=INR(kinds,(normals,st)) /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   source_nfsExecuted r env ctx st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`find:kname->constant_info option`;`p:source_block_shape`;`cvs:constant_val list`;
    `css:((constant_val#num)list)list`;`kinds:((source_nest_kind list)list)list`;`normals:(kexpr list)list`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `holes:kexpr list`;`source_emptyNestState`;`(outs:((source_nest_kind list#kexpr)list)list,st:source_nest_state)`]
    SOURCE_NEST_ROOT_EXECUTED) THEN ASM_REWRITE_TAC[SOURCE_NFS_EXECUTED_EMPTY;SND]);;
let SOURCE_BLOCK_PASS_EXECUTED_TABLE = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    ALL(source_nfExecution r(source_flattenEnv(source_passEnv q))ctx)(source_passTable q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nfsExecuted r(source_flattenEnv(source_passEnv q))ctx before` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_EXECUTED THEN
    MAP_EVERY EXISTS_TAC[`Env_find(source_flattenEnv(source_passEnv q))`;`source_passShape q`;`source_passFormers q`;
      `source_passCtors q`;`source_passKinds q`;`source_passNormals q`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfsExecuted r(source_flattenEnv(source_passEnv q))ctx after` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEEDS_EXECUTED THEN
    MAP_EVERY EXISTS_TAC[`source_classSeeds ctx holes(source_passClasses q)`;`before:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NFS_EXECUTED]);;
let source_nf_pass_execution_theorems=[
 "SOURCE_BLOCK_POSITIVITY_EXECUTED",SOURCE_BLOCK_POSITIVITY_EXECUTED;
 "SOURCE_BLOCK_PASS_EXECUTED_TABLE",SOURCE_BLOCK_PASS_EXECUTED_TABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF PASS EXECUTION VERIFIED] %s\n%!" name)source_nf_pass_execution_theorems;;
