(* The accepted forest retains both canonical bindings and actual
   inherited-container query provenance, ready for semantic node contexts. *)
open Con_leche;;
open Source_positivity_bound_accepted_certificate;;
open Source_positivity_bound_seed_certificate;;
open Source_positivity_bound_certificate;;
open Source_positivity_instantiated_certificate;;
open Source_positivity_certified_forest;;
open Source_positivity_seed_container_keys;;
open Source_positivity_seed_outside_keys;;
open Source_positivity_leaf_keys;;
open Source_positivity_outside_keys;;
open Source_positivity_node_container_keys;;
open Source_positivity_node_structure;;
let SOURCE_POS_ACCEPTED_FOREST = new_definition
 `source_posAcceptedForest r q ctx holes forests = APPEND(source_flat forests)
   (MAP(\seed. source_posBoundSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
     (APPEND(source_ctxParams ctx)holes)(FST seed))(source_classSeeds ctx holes(source_passClasses q)))`;;
let SOURCE_BLOCK_PASS_LEAF_KEYS = prove
 (`!r fe p isRec q ctx holes forests.
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   ALL2(\cs ts. source_posInstDeriv r(source_flattenEnv(source_passEnv q))ctx
    (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_ctxNames ctx)holes cs)ts)
    (source_passCtors q)forests /\
   source_posBoundCertifiedForest r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
    (APPEND(source_ctxParams ctx)holes)(source_posAcceptedForest r q ctx holes forests) /\
   (!seed. MEM seed(source_classSeeds ctx holes(source_passClasses q)) ==>
    source_posKey(source_posBoundSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
      (APPEND(source_ctxParams ctx)holes)(FST seed))=FST seed) ==>
   ALL(source_posLeafKey ctx)(source_posForest(source_posAcceptedForest r q ctx holes forests))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_PASS_SEED_CONTAINER_KEYS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
    `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_PASS_SEED_OUTSIDE_KEYS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_POS_ACCEPTED_FOREST;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_ROOT_LEAF_KEYS THEN MAP_EVERY EXISTS_TAC
     [`source_passCtors q`;`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`holes:kexpr list`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_POS_SEED_FOREST_LEAF_KEYS THEN MAP_EVERY EXISTS_TAC
   [`r:source_calls`;`source_flattenEnv(source_passEnv q)`] THEN CONJ_TAC THENL
   [UNDISCH_TAC `source_posBoundCertifiedForest r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
     (APPEND(source_ctxParams ctx)holes)(source_posAcceptedForest r q ctx holes forests)` THEN
    REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_FOREST;SOURCE_POS_INST_CERTIFIED_FOREST;SOURCE_POS_CERTIFIED_FOREST;
     SOURCE_POS_ACCEPTED_FOREST;SOURCE_POS_FOREST_APPEND;ALL_APPEND] THEN MESON_TAC[];
    REWRITE_TAC[ALL_MAP;o_DEF;GSYM ALL_MEM] THEN X_GEN_TAC `seed:source_nest_key#num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SOURCE_POS_LEAF_KEY;SOURCE_POS_OUTSIDE_KEY;SOURCE_POS_CONTAINER_KEY] THEN
    ASM_MESON_TAC[ALL_MEM]]);;
let SOURCE_BLOCK_PASS_PREPARED_FOREST = prove
 (`!S cval phi r fe p isRec q.
   source_callsSound S cval(source_flattenEnv(source_passEnv q))phi r /\
   source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes forests.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    ALL2(\cs ts. source_posInstDeriv r(source_flattenEnv(source_passEnv q))ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
      (source_ctxNames ctx)holes cs)ts)(source_passCtors q)forests /\
    source_posBoundCertifiedForest r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
     (APPEND(source_ctxParams ctx)holes)(source_posAcceptedForest r q ctx holes forests) /\
    ALL(source_posLeafKey ctx)(source_posForest(source_posAcceptedForest r q ctx holes forests)) /\
    (!seed. MEM seed(source_classSeeds ctx holes(source_passClasses q)) ==>
     source_posKey(source_posBoundSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
       (APPEND(source_ctxParams ctx)holes)(FST seed))=FST seed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`r:source_calls`;
   `fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]SOURCE_BLOCK_PASS_BOUND_CERTIFIED_FOREST) THEN
  ASM_REWRITE_TAC[GSYM SOURCE_POS_ACCEPTED_FOREST] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list`
    (X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`;`forests:(source_pos_tree list)list`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_PASS_LEAF_KEYS THEN
  MAP_EVERY EXISTS_TAC[`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN ASM_REWRITE_TAC[]);;
let source_positivity_prepared_forest_theorems=[
 "SOURCE_BLOCK_PASS_LEAF_KEYS",SOURCE_BLOCK_PASS_LEAF_KEYS;
 "SOURCE_BLOCK_PASS_PREPARED_FOREST",SOURCE_BLOCK_PASS_PREPARED_FOREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY PREPARED FOREST VERIFIED] %s\n%!" name)source_positivity_prepared_forest_theorems;;
