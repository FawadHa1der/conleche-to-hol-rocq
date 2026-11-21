(* Accepted block execution constructs a forest whose every key is bound
   in its actual canonical ancestor stack, with all constructor records. *)
open Con_leche;;
open Source_positivity_instantiated_pass;;
open Source_positivity_pass_binding_inputs;;
open Source_positivity_bound_root_certificate;;
open Source_positivity_bound_seed_certificate;;
open Source_positivity_bound_certificate;;
let SOURCE_BLOCK_PASS_BOUND_CERTIFIED_FOREST = prove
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
     (APPEND(source_ctxParams ctx)holes)
     (APPEND(source_flat forests)
      (MAP(\seed. source_posBoundSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
        (APPEND(source_ctxParams ctx)holes)(FST seed))(source_classSeeds ctx holes(source_passClasses q)))) /\
    (!seed. MEM seed(source_classSeeds ctx holes(source_passClasses q)) ==>
     source_posKey(source_posBoundSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
       (APPEND(source_ctxParams ctx)holes)(FST seed))=FST seed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_INST_FORESTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
   `ctx:source_nest_ctx`;`holes:kexpr list`]SOURCE_BLOCK_PASS_BINDING_INPUTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`phi:kname->num`;`r:source_calls`;
   `source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`holes:kexpr list`;
   `source_passCtors q`;`source_passTable q`]SOURCE_POS_BOUND_ROOT_CERTIFICATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL[`source_classSeeds ctx holes(source_passClasses q)`;`S:st_ops`;`cval:kname->(kname->num)->V`;
   `phi:kname->num`;`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;
   `source_passTable q`;`APPEND(source_ctxParams ctx)holes`]SOURCE_POS_BOUND_SEEDS_CERTIFIED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`;`forests:(source_pos_tree list)list`] THEN
  ASM_REWRITE_TAC[SOURCE_POS_BOUND_CERTIFIED_APPEND]);;
let source_positivity_bound_accepted_certificate_theorems=[
 "SOURCE_BLOCK_PASS_BOUND_CERTIFIED_FOREST",SOURCE_BLOCK_PASS_BOUND_CERTIFIED_FOREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY BOUND ACCEPTED CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_bound_accepted_certificate_theorems;;
