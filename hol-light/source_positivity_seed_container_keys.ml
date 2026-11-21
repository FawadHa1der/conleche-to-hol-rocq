(* Actual class-major container queries survive seed canonicalization:
   restoration maps parameters without changing the name or their count. *)
open Con_leche;;
open Source_major_arity_run;;
open Source_container_lookup_scope;;
open Source_block_seed_run;;
open Source_checked_prefix_context;;
let SOURCE_CLASS_SEEDS_CONTAINER_KEYS = prove
 (`!ctx holes ms env p.
   source_ctxFind ctx=Env_find env /\ ALL(source_majorArityRun env p)ms ==>
   ALL(\seed. ?cs. source_nestContainer ctx(source_keyName(FST seed))=
    SOME(LENGTH(source_keyArgs(FST seed)),cs))(source_classSeeds ctx holes ms)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM ALL_MEM] THEN
  REWRITE_TAC[SOURCE_CLASS_SEEDS;SOURCE_FILTER_MAP_MEMBER] THEN X_GEN_TAC `seed:source_nest_key#num` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:source_target_major` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `source_majorMember m`(cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `i:num` ASSUME_TAC)) THEN
  FIRST_X_ASSUM(fun th->RULE_ASSUM_TAC(REWRITE_RULE[th;distinctness "option";injectivity "option"]) THEN ASSUME_TAC th) THENL
   [FIRST_X_ASSUM(fun th->let _,b=dest_eq(concl th) in if b=`seed:source_nest_key#num` then SUBST_ALL_TAC(SYM th) else failwith "seed output") THEN
    SUBGOAL_THEN `source_majorArityRun env p m` MP_TAC THENL [ASM_MESON_TAC[ALL_MEM];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_MAJOR_ARITY_RUN;SOURCE_NEST_SEED_OF;FST;SOURCE_KEYNAME;SOURCE_KEYARGS;LENGTH_MAP] THEN
    STRIP_TAC THEN EXISTS_TAC `source_majorCtors m` THEN ASM_SIMP_TAC[SOURCE_NEST_CONTAINER_TARGET];
    ASM_MESON_TAC[]]);;
let SOURCE_BLOCK_PASS_SEED_CONTAINER_KEYS = prove
 (`!r fe p isRec q ctx holes.
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) ==>
   ALL(\seed. ?cs. source_nestContainer ctx(source_keyName(FST seed))=
    SOME(LENGTH(source_keyArgs(FST seed)),cs))(source_classSeeds ctx holes(source_passClasses q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_CLASS_SEEDS_CONTAINER_KEYS THEN MAP_EVERY EXISTS_TAC
   [`source_flattenEnv(source_passEnv q)`;`source_passShape q`] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];
    MATCH_MP_TAC SOURCE_BLOCK_CLASSES_ARITY_RUN THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`source_ctxParams ctx`;`source_passCtors q`;`source_passReading q`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_BLOCK_PASS_PARAMETER_LENGTH;LE_REFL]]);;
let source_positivity_seed_container_keys_theorems=[
 "SOURCE_CLASS_SEEDS_CONTAINER_KEYS",SOURCE_CLASS_SEEDS_CONTAINER_KEYS;
 "SOURCE_BLOCK_PASS_SEED_CONTAINER_KEYS",SOURCE_BLOCK_PASS_SEED_CONTAINER_KEYS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY SEED CONTAINER KEYS VERIFIED] %s\n%!" name)source_positivity_seed_container_keys_theorems;;
