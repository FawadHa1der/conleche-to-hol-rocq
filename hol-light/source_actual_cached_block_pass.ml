(* Literal cached checkBlockPassS composition. The result retains the
   indexed environment alongside the full-table pass record; its matching
   environment field is established by construction, not assumed. *)
open Con_leche;;
open Source_actual_cached_block_prefix;;
open Source_actual_cached_constructor;;
open Source_actual_cached_classes;;
open Source_actual_cached_block_positivity;;
open Source_actual_cached_nest_roots;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_invariant;;
open Source_cached_install_guards;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_shape;;
open Source_nest_records;;
open Source_class_targets;;
open Source_table_records;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_BLOCK_PASS = new_definition
 `source_actualCachedBlockPass fuel mode exclusive key fe p isRec=
   source_cachedBind(source_actualCachedBlockCtorPrefix fuel mode exclusive key fe p isRec)(\ind.
   let fe1=FST ind in let cvs=FST(SND ind) in let p1=FST(SND(SND ind)) in
   let ctors=FST(SND(SND(SND ind))) in let sorts=SND(SND(SND(SND ind))) in
   source_cachedBind(source_cachedLift(source_blockNestCtx p1 cvs(source_indexedFind fe1)))(\q.
   let ctx=FST q in let holes=SND q in
   source_cachedBind(source_actualCachedCheckBlockClasses fuel mode fe1 p1(source_ctxParams ctx)ctors)(\cls.
   source_cachedBind(source_actualCachedBlockPositivity fuel mode fe1 p1 cvs ctors)(\pos.
   source_cachedBind(source_actualCachedNestSeeds(source_classSeeds ctx holes(SND cls))fuel mode fe1 ctx(SND(SND pos)))(\nest.
    source_cachedPure(fe1,SourceBlockPass(source_indexedEnv fe1)cvs p1 ctors sorts
     (FST pos)(FST(SND pos))(source_ctxParams ctx)(FST cls)(SND cls)(source_stateCtorNfs nest)))))))`;;
let SOURCE_ACTUAL_CACHED_BLOCK_PASS_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec st fe1 q next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec st=INR((fe1,q),next) ==>
   source_passEnv q=source_indexedEnv fe1 /\ fe1=source_indexedMake(source_indexedEnv fe1) /\
   source_fullTablesWF(source_indexedEnv fe1) /\ source_fullTables(source_indexedEnv fe1)=source_fullTables before /\
   source_envScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv fe1)) /\
   ALL(\cv.source_frame 0(cv_type cv))(source_passFormers q) /\
   ALL(ALL(\c.source_frame 0(cv_type(FST c))))(source_passCtors q) /\
   source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   source_fuelRuns(\f.source_checkBlockPass(source_pureKnot mode f)before p isRec)q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?cvs p1 ctors sorts afterCtors ctx holes rd ms afterClasses kinds normals nest afterPos finalNest.
   source_actualCachedBlockCtorPrefix fuel mode exclusive key(source_indexedMake before)p isRec st=
    INR((fe1,cvs,p1,ctors,sorts),afterCtors) /\
   source_blockNestCtx p1 cvs(source_indexedFind fe1)=INR(ctx,holes) /\
   source_actualCachedCheckBlockClasses fuel mode fe1 p1(source_ctxParams ctx)ctors afterCtors=
    INR((rd,ms),afterClasses) /\
   source_actualCachedBlockPositivity fuel mode fe1 p1 cvs ctors afterClasses=INR((kinds,normals,nest),afterPos) /\
   source_actualCachedNestSeeds(source_classSeeds ctx holes ms)fuel mode fe1 ctx nest afterPos=INR(finalNest,next) /\
   q=SourceBlockPass(source_indexedEnv fe1)cvs p1 ctors sorts kinds normals(source_ctxParams ctx)rd ms
    (source_stateCtorNfs finalNest)`
   (X_CHOOSE_THEN `cvs:constant_val list`(X_CHOOSE_THEN `p1:source_block_shape`
    (X_CHOOSE_THEN `ctors:((constant_val#num)list)list`(X_CHOOSE_THEN `sorts:((klevel list)list)list`
     (X_CHOOSE_THEN `afterCtors:source_cached_state`(X_CHOOSE_THEN `ctx:source_nest_ctx`
      (X_CHOOSE_THEN `holes:kexpr list`(X_CHOOSE_THEN `rd:source_class_read`
       (X_CHOOSE_THEN `ms:source_target_major list`(X_CHOOSE_THEN `afterClasses:source_cached_state`
        (X_CHOOSE_THEN `kinds:((source_nest_kind list)list)list`(X_CHOOSE_THEN `normals:(kexpr list)list`
         (X_CHOOSE_THEN `nest:source_nest_state`(X_CHOOSE_THEN `afterPos:source_cached_state`
          (X_CHOOSE_THEN `finalNest:source_nest_state` STRIP_ASSUME_TAC))))))))))))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_PASS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  MP_TAC(SPECL[`fuel:num`;`mode:source_mode`;`exclusive:kexpr->bool`;`key:kexpr->num->num`;
   `before:source_full_env`;`p:source_block_shape`;`isRec:bool`;`st:source_cached_state`;
   `fe1:source_indexed_env`;`cvs:constant_val list`;`p1:source_block_shape`;
   `ctors:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`afterCtors:source_cached_state`]
    SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX_SIMULATION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!name.source_indexedFind fe1 name=Env_find(source_flattenEnv(source_indexedEnv fe1))name) /\
   (!name field.source_indexedFindProj fe1 name field=Env_findProj(source_flattenEnv(source_indexedEnv fe1))name field)`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_FORMER_READS;SOURCE_ACTUAL_CACHED_BLOCK_CTOR_PREFIX;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_FLUSH_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))afterClasses /\
   source_blockNestCtx p1 cvs(Env_find(source_flattenEnv(source_indexedEnv fe1)))=INR(ctx,holes) /\
   ?first.source_checkBlockInds(source_pureKnot mode first)(source_flattenEnv before)p isRec=
      INR(source_flattenEnv(source_indexedEnv fe1),cvs,p1) /\
    source_checkBlockCtors(source_pureKnot mode first)(source_flattenEnv(source_indexedEnv fe1))
     (source_flattenEnv(source_indexedEnv fe1))p1(source_zip(source_bs_members p1)cvs)=INR(ctors,sorts) /\
    source_checkBlockClasses(source_pureKnot mode first)(source_flattenEnv(source_indexedEnv fe1))p1
     (source_ctxParams ctx)ctors=INR(rd,ms)`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `first:num` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_CLASS_PREFIX_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))afterPos /\
   source_fuelRuns(\f.source_checkBlockPositivity(source_pureKnot mode f)
    (source_flattenEnv(source_indexedEnv fe1))(Env_find(source_flattenEnv(source_indexedEnv fe1)))p1 cvs ctors)
    (kinds,normals,nest)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_POSITIVITY_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode(source_flattenEnv(source_indexedEnv fe1))next /\
   ?last.source_checkBlockClasses(source_pureKnot mode last)(source_flattenEnv(source_indexedEnv fe1))p1
     (source_ctxParams ctx)ctors=INR(rd,ms) /\
    source_nestSeeds(source_pureKnot mode last)(source_flattenEnv(source_indexedEnv fe1))ctx
     (source_classSeeds ctx holes ms)nest=INR finalNest`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `last:num` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_SEEDS_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_PASS_ENV;SOURCE_PASS_FORMERS;SOURCE_PASS_CTORS] THEN
  UNDISCH_TAC `source_fuelRuns(\f.source_checkBlockPositivity(source_pureKnot mode f)
    (source_flattenEnv(source_indexedEnv fe1))(Env_find(source_flattenEnv(source_indexedEnv fe1)))p1 cvs ctors)
    (kinds,normals,nest)` THEN REWRITE_TAC[SOURCE_FUEL_RUNS] THEN
  DISCH_THEN(X_CHOOSE_TAC `positive:num`) THEN
  ABBREV_TAC `common=first+positive+last` THEN
  SUBGOAL_THEN `source_checkBlockInds(source_pureKnot mode common)(source_flattenEnv before)p isRec=
      INR(source_flattenEnv(source_indexedEnv fe1),cvs,p1) /\
    source_checkBlockCtors(source_pureKnot mode common)(source_flattenEnv(source_indexedEnv fe1))
     (source_flattenEnv(source_indexedEnv fe1))p1(source_zip(source_bs_members p1)cvs)=INR(ctors,sorts) /\
    source_checkBlockClasses(source_pureKnot mode common)(source_flattenEnv(source_indexedEnv fe1))p1
     (source_ctxParams ctx)ctors=INR(rd,ms) /\
    source_checkBlockPositivity(source_pureKnot mode common)(source_flattenEnv(source_indexedEnv fe1))
     (Env_find(source_flattenEnv(source_indexedEnv fe1)))p1 cvs ctors=INR(kinds,normals,nest) /\
    source_nestSeeds(source_pureKnot mode common)(source_flattenEnv(source_indexedEnv fe1))ctx
     (source_classSeeds ctx holes ms)nest=INR finalNest` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "common" THEN ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;SOURCE_ORIGINAL_BLOCK_INDS_MONOTONE;
     SOURCE_ORIGINAL_BLOCK_CTORS_MONOTONE;SOURCE_ORIGINAL_BLOCK_CLASSES_MONOTONE;
     SOURCE_ORIGINAL_BLOCK_POSITIVITY_MONOTONE;SOURCE_ORIGINAL_NEST_SEEDS_MONOTONE;
     ARITH_RULE `first<=first+positive+last`;ARITH_RULE `positive<=first+positive+last`;
     ARITH_RULE `last<=first+positive+last`];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `common:num` THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_BLOCK_PASS;SOURCE_BIND_INR;LET_DEF;LET_END_DEF;FST;SND]);;
let source_actual_cached_block_pass_theorems=[
 "SOURCE_ACTUAL_CACHED_BLOCK_PASS_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_PASS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK PASS VERIFIED] %s\n%!" name)source_actual_cached_block_pass_theorems;;
