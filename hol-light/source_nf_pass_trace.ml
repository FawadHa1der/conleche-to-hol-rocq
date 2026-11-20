(* Every retained entry of a successful actual block pass has a concrete
   crest/inference/sort/field execution witness, including later seeds. *)
open Con_leche;;
open Source_nf_trace_rules;;
open Source_block_seed_run;;
open Source_nest_root;;
let SOURCE_BLOCK_POSITIVITY_TRACED = prove
 (`!r env find p cvs css kinds normals st ctx holes.
   source_checkBlockPositivity r env find p cvs css=INR(kinds,(normals,st)) /\
   source_blockNestCtx p cvs find=INR(ctx,holes) ==>
   source_nfAll(source_nfTraced r env ctx css holes)st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`find:kname->constant_info option`;`p:source_block_shape`;`cvs:constant_val list`;
    `css:((constant_val#num)list)list`;`kinds:((source_nest_kind list)list)list`;`normals:(kexpr list)list`;`st:source_nest_state`]
    SOURCE_BLOCK_POSITIVITY_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
    (X_CHOOSE_THEN `outs:((source_nest_kind list#kexpr)list)list` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`css:((constant_val#num)list)list`;`source_nfTraced r env ctx css holes`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;
    `holes:kexpr list`;`source_emptyNestState`;`(outs:((source_nest_kind list#kexpr)list)list,st:source_nest_state)`]
    SOURCE_NEST_ROOT_PROPERTY) THEN ASM_REWRITE_TAC[SOURCE_NF_ALL_EMPTY;SND;SOURCE_NF_TRACE_ROOT_RULES;SOURCE_NF_TRACE_NESTED_RULE]);;
let SOURCE_BLOCK_PASS_TRACED_TABLE = prove
 (`!r fe p isRec q. source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    ALL(source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes)(source_passTable q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `source_nfAll(source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes)before` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_POSITIVITY_TRACED THEN
    MAP_EVERY EXISTS_TAC[`Env_find(source_flattenEnv(source_passEnv q))`;`source_passShape q`;`source_passFormers q`;
      `source_passKinds q`;`source_passNormals q`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nfAll(source_nfTraced r(source_flattenEnv(source_passEnv q))ctx(source_passCtors q)holes)after` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_SEEDS_PROPERTY THEN
    MAP_EVERY EXISTS_TAC[`source_classSeeds ctx holes(source_passClasses q)`;`r:source_calls`;
      `source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`before:source_nest_state`] THEN ASM_REWRITE_TAC[SOURCE_NF_TRACE_NESTED_RULE];ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_NF_ALL]);;
let source_nf_pass_trace_theorems=[
 "SOURCE_BLOCK_POSITIVITY_TRACED",SOURCE_BLOCK_POSITIVITY_TRACED;
 "SOURCE_BLOCK_PASS_TRACED_TABLE",SOURCE_BLOCK_PASS_TRACED_TABLE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NF PASS TRACE VERIFIED] %s\n%!" name)source_nf_pass_trace_theorems;;
