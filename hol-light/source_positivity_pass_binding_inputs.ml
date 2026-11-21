(* Actual accepted declaration, context and class checks supply every
   starting binding premise of the root and seed forest inductions. *)
open Con_leche;;
open Source_normal_pass_scope;;
open Source_block_seed_run;;
open Source_class_seed_bindings;;
open Source_block_crest;;
let SOURCE_BLOCK_PASS_BINDING_INPUTS = prove
 (`!r fe p isRec q ctx holes.
   source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) ==>
   source_envScoped(source_flattenEnv(source_passEnv q)) /\
   source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
   LENGTH(APPEND(source_ctxParams ctx)holes)=source_hiAt ctx 0 /\ LENGTH holes=LENGTH(source_ctxNames ctx) /\
   source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   ALL(ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0))(source_passCtors q) /\
   ALL(\seed. ALL(\a. source_frame(source_hiAt ctx 0)a /\
    source_knownVariables(APPEND(source_ctxParams ctx)holes)a)(source_keyArgs(FST seed)))
    (source_classSeeds ctx holes(source_passClasses q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]Source_block_crest.SOURCE_BLOCK_CONTEXT_GEOMETRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN;SOURCE_CTXFIND];ALL_TAC] THEN
  SUBGOAL_THEN `source_boundVariables(APPEND(source_ctxParams ctx)holes)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_NEST_BINDINGS THEN MAP_EVERY EXISTS_TAC
     [`source_passShape q`;`source_passFormers q`;`Env_find(source_flattenEnv(source_passEnv q))`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ALL_MEM;SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS;toConstantVal];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
    (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_BLOCK_CLASS_SEEDS_BINDINGS THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`source_flattenEnv(source_passEnv q)`;
    `source_passShape q`;`source_passFormers q`;`source_passCtors q`;`source_passReading q`] THEN
  ASM_REWRITE_TAC[]);;
let source_positivity_pass_binding_inputs_theorems=[
 "SOURCE_BLOCK_PASS_BINDING_INPUTS",SOURCE_BLOCK_PASS_BINDING_INPUTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PASS BINDING INPUTS VERIFIED] %s\n%!" name)source_positivity_pass_binding_inputs_theorems;;
