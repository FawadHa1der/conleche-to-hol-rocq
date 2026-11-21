(* The actual accepted block constructs a complete certified forest:
   root constructor visits followed by the executed outside-class seeds. *)
open Con_leche;;
open Source_positivity_pass_records;;
open Source_positivity_certified_forest;;
open Source_positivity_certified_roots;;
open Source_positivity_certified_seeds;;
open Source_normal_pass_scope;;
open Source_class_seed_frames;;
open Source_block_seed_run;;
let SOURCE_BLOCK_PASS_SEED_ARGUMENT_BOUNDS = prove
 (`!r fe p isRec q ctx holes.
   source_envScoped(source_flattenEnv fe) /\
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) ==>
   ALL(\seed. ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)
    (source_keyArgs(FST seed)))(source_classSeeds ctx holes(source_passClasses q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_DECLARATION_SCOPE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`(X_CHOOSE_THEN `holes':kexpr list`
   (X_CHOOSE_THEN `before:source_nest_state`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `ctx':source_nest_ctx=ctx /\ holes':kexpr list=holes` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM SUBST_VAR_TAC) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;
   `source_flattenEnv(source_passEnv q)`;`source_passShape q`;`source_passFormers q`;
   `ctx:source_nest_ctx`;`holes:kexpr list`;`source_passCtors q`;`source_passReading q`;`source_passClasses q`]
   SOURCE_BLOCK_CLASS_SEEDS_FRAMED) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM;SOURCE_FRAME] THEN MESON_TAC[SOURCE_WSCOPED_RANGE]);;
let SOURCE_BLOCK_PASS_CERTIFIED_FOREST = prove
 (`!r fe p isRec q.
   source_envScoped(source_flattenEnv fe) /\ source_checkBlockPass r fe p isRec=INR q ==>
   ?ctx holes forests.
    source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
    ALL2(\cs ts. source_posDeriv r(source_flattenEnv(source_passEnv q))ctx
     (SourcePosCtors[](source_hiAt ctx 0)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)
      (source_ctxNames ctx)holes cs)ts)(source_passCtors q)forests /\
    source_posCertifiedForest r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)
     (APPEND(source_flat forests)
      (MAP(\seed. source_posSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)(FST seed))
       (source_classSeeds ctx holes(source_passClasses q)))) /\
    (!seed. MEM seed(source_classSeeds ctx holes(source_passClasses q)) ==>
     source_posKey(source_posSeedNode r(source_flattenEnv(source_passEnv q))ctx(source_passTable q)(FST seed))=FST seed)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
   SOURCE_BLOCK_PASS_RECORDED_FORESTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ctx:source_nest_ctx`(X_CHOOSE_THEN `holes:kexpr list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;
   `holes:kexpr list`;`source_passCtors q`;`source_passTable q`] SOURCE_POS_ROOT_CERTIFICATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `forests:(source_pos_tree list)list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ALL(\seed. ALL(\x. source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx 0)
     (source_keyArgs(FST seed)))(source_classSeeds ctx holes(source_passClasses q))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_BLOCK_PASS_SEED_ARGUMENT_BOUNDS THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(ISPECL[`source_classSeeds ctx holes(source_passClasses q)`;`r:source_calls`;
   `source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`source_passTable q`] SOURCE_POS_SEEDS_CERTIFIED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`holes:kexpr list`;`forests:(source_pos_tree list)list`] THEN
  ASM_REWRITE_TAC[SOURCE_POS_CERTIFIED_APPEND]);;
let source_positivity_accepted_certificate_theorems=[
 "SOURCE_BLOCK_PASS_SEED_ARGUMENT_BOUNDS",SOURCE_BLOCK_PASS_SEED_ARGUMENT_BOUNDS;
 "SOURCE_BLOCK_PASS_CERTIFIED_FOREST",SOURCE_BLOCK_PASS_CERTIFIED_FOREST];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE POSITIVITY ACCEPTED CERTIFICATE VERIFIED] %s\n%!" name)source_positivity_accepted_certificate_theorems;;
