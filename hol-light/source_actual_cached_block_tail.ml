(* The literal cached tail and block driver. The generator's final flush
   is retained through record construction and the state-neutral table
   installer; the block's separate entry flush is also executed. *)
open Con_leche;;
open Source_actual_cached_pass_generator;;
open Source_actual_cached_gen_rec;;
open Source_actual_cached_rec_store;;
open Source_actual_cached_tables;;
open Source_actual_cached_tail_entry;;
open Source_actual_cached_block_pass;;
open Source_actual_cached_former_batch;;
open Source_actual_cached_index_sorts;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_table_records;;
open Source_full_dispatch;;
open Source_rec_store;;
open Source_rec_stage;;
open Source_block_tail;;
open Source_block_pass_records;;
open Source_block_shape;;
open Source_block_metadata;;
open Source_nest_root;;
open Source_projection_install;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_BLOCK_TAIL = new_definition
 `source_actualCachedBlockTail fuel mode exclusive key block fe1 q=
   source_cachedBind(source_actualCachedTailEntry fuel mode fe1 q)(\entry.
   let fe2=FST entry in
   source_cachedBind(source_actualCachedGenRecCheck fuel mode exclusive key fe2(source_passShape q)
    (source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block)(\out.
   let recs=source_blockRecInfosTF out(source_indexedFind fe2)(source_passShape q)0 in
   source_actualCachedBlockTables
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))
    exclusive key(source_passShape q)(source_indexedPushAll recs fe2)))`;;
let SOURCE_ORIGINAL_BLOCK_TAIL_MONOTONE = prove
 (`!mode block q.source_fuelMonotone(\f.source_checkBlockTail(source_pureKnot mode f)block q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK_TAIL;LET_DEF;LET_END_DEF] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_GEN_REC_MONOTONE] THEN
  GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN MESON_TAC[]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TAIL_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec block initial fe1 q afterPass result next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)initial /\
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec initial=
    INR((fe1,q),afterPass) /\
   source_actualCachedBlockTail fuel mode exclusive key block fe1 q afterPass=INR(result,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   result=source_indexedMake(source_indexedEnv result) /\
   ?f.source_checkBlockPass(source_pureKnot mode f)before p isRec=INR q /\
    source_checkBlockTail(source_pureKnot mode f)block q=INR(source_indexedEnv result)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?fe2 isorts afterCtors out afterRules.
   source_actualCachedTailEntry fuel mode fe1 q afterPass=INR((fe2,isorts),afterCtors) /\
   source_actualCachedGenRecCheck fuel mode exclusive key fe2(source_passShape q)
    (source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block afterCtors=INR(out,afterRules) /\
   source_actualCachedBlockTables
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))
    exclusive key(source_passShape q)
    (source_indexedPushAll(source_blockRecInfosTF out(source_indexedFind fe2)(source_passShape q)0)fe2)afterRules=
     INR(result,next)`
   (X_CHOOSE_THEN `fe2:source_indexed_env`(X_CHOOSE_THEN `isorts:(klevel list)list`
    (X_CHOOSE_THEN `afterCtors:source_cached_state`
     (X_CHOOSE_THEN `out:(constant_val#source_target_major#kexpr list)list`
      (X_CHOOSE_THEN `afterRules:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TAIL;SOURCE_CACHED_BIND_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `fe2=source_indexedMake(source_indexedEnv fe2) /\
   source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q) /\
   (!nextEnv.source_cachedOK mode nextEnv afterRules) /\ source_cachedResidue afterRules /\
   ?f.source_checkBlockPass(source_pureKnot mode f)before p isRec=INR q /\
    source_checkBlockIdxSorts(source_pureKnot mode f)(source_flattenEnv(source_passEnv q))
     (source_passShape q)(source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR isorts /\
    source_genRecCheck(source_pureKnot mode f)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_passShape q)(source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
     (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PASS_GENERATOR_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_flattenEnv(source_indexedEnv fe2)=
   source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`
   ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q)`] THEN
    MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS_TABLES];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedPushAll(source_blockRecInfosTF out(source_indexedFind fe2)(source_passShape q)0)fe2=
   source_indexedMake(source_fullSetConsts(env_consts(source_consBlockRecsT
    (Env_find(source_flattenEnv(source_indexedEnv fe2)))(source_passShape q)0 out
     (source_flattenEnv(source_indexedEnv fe2))))(source_passEnv q))` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `fe2=source_indexedMake(source_indexedEnv fe2)`] THEN
    REWRITE_TAC[SOURCE_INDEXED_STORED_RECS_CANONICAL;SOURCE_INDEXED_MAKE_ENV] THEN
    ASM_REWRITE_TAC[SOURCE_FULL_SET_CONSTS;SOURCE_FULL_TABLES];ALL_TAC] THEN
  SUBGOAL_THEN `next=afterRules /\ ?after.
   source_checkBlockTables(source_passShape q)
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))
    (source_fullSetConsts(env_consts(source_consBlockRecsT
     (Env_find(source_flattenEnv(source_indexedEnv fe2)))(source_passShape q)0 out
      (source_flattenEnv(source_indexedEnv fe2))))(source_passEnv q))=INR after /\
   result=source_indexedMake after`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TABLES_CANONICAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_MAKE_ENV] THEN EXISTS_TAC `f:num` THEN
  ASM_REWRITE_TAC[SOURCE_BLOCK_TAIL_RUN;LET_DEF;LET_END_DEF] THEN
  MAP_EVERY EXISTS_TAC[`isorts:(klevel list)list`;`out:(constant_val#source_target_major#kexpr list)list`] THEN
  ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_CHECK_BLOCK = new_definition
 `source_actualCachedCheckBlock fuel mode exclusive key fe block p=
   source_cachedBind(source_cachedLift(source_guard
    (source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\ source_nameNodup(source_memberNames p))
     SourceInvalid SourceDuplicateName))(\unused.
   source_cachedBind source_cachedFlush(\unused.
   source_cachedBind(source_actualCachedBlockPass fuel mode exclusive key fe p(source_blockRawRec p))(\entry.
    source_actualCachedBlockTail fuel mode exclusive key block(FST entry)(SND entry))))`;;
let SOURCE_ORIGINAL_CHECK_BLOCK_MONOTONE = prove
 (`!mode before block p.source_fuelMonotone(\f.source_checkBlock(source_pureKnot mode f)before block p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CHECK_BLOCK] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE;SOURCE_ORIGINAL_BLOCK_TAIL_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_CHECK_BLOCK_SIMULATION = prove
 (`!fuel mode exclusive key before block p st result next.
   source_fueledPrefixShape before /\ source_cachedResidue st /\
   source_actualCachedCheckBlock fuel mode exclusive key(source_indexedMake before)block p st=INR(result,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   result=source_indexedMake(source_indexedEnv result) /\
   source_fuelRuns(\f.source_checkBlock(source_pureKnot mode f)before block p)(source_indexedEnv result)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\
   source_nameNodup(source_memberNames p) /\ ?fe1 q afterPass.
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p(source_blockRawRec p)
    (source_cachedFlushed st)=INR((fe1,q),afterPass) /\
   source_actualCachedBlockTail fuel mode exclusive key block fe1 q afterPass=INR(result,next)`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `fe1:source_indexed_env`(X_CHOOSE_THEN `q:source_block_pass`
     (X_CHOOSE_THEN `afterPass:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_BLOCK;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;
     SOURCE_CACHED_FLUSH_RUN;SOURCE_GUARD_RUN;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `(!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   result=source_indexedMake(source_indexedEnv result) /\
   ?f.source_checkBlockPass(source_pureKnot mode f)before p(source_blockRawRec p)=INR q /\
    source_checkBlockTail(source_pureKnot mode f)block q=INR(source_indexedEnv result)`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:num` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TAIL_SIMULATION;SOURCE_CACHED_FLUSH_OK];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `f:num` THEN
  REWRITE_TAC[SOURCE_CHECK_BLOCK_RUN] THEN ASM_MESON_TAC[]);;
let source_actual_cached_block_tail_theorems=[
 "SOURCE_ORIGINAL_BLOCK_TAIL_MONOTONE",SOURCE_ORIGINAL_BLOCK_TAIL_MONOTONE;
 "SOURCE_ACTUAL_CACHED_BLOCK_TAIL_SIMULATION",SOURCE_ACTUAL_CACHED_BLOCK_TAIL_SIMULATION;
 "SOURCE_ORIGINAL_CHECK_BLOCK_MONOTONE",SOURCE_ORIGINAL_CHECK_BLOCK_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CHECK_BLOCK_SIMULATION",SOURCE_ACTUAL_CACHED_CHECK_BLOCK_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED BLOCK TAIL VERIFIED] %s\n%!" name)source_actual_cached_block_tail_theorems;;
