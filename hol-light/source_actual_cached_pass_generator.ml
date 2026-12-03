(* The actual pass supplies every local syntactic input of generation.
   The constructor-index transition supplies its environment, and all
   three successful stages share a derived original fuel witness. *)
open Con_leche;;
open Source_actual_cached_gen_rec;;
open Source_actual_cached_tail_entry;;
open Source_actual_cached_block_pass;;
open Source_actual_cached_class_nfs;;
open Source_actual_cached_index_sorts;;
open Source_cached_bulk_step_joins;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_fueled_scopes;;
open Source_indexed_env;;
open Source_table_records;;
open Source_full_dispatch;;
open Source_block_metadata;;
open Source_block_pass;;
open Source_block_pass_records;;
open Source_block_seed_run;;
open Source_pass_parameter_bindings;;
open Source_hole_binding_scope;;
open Source_rec_stage;;
open Source_nest_root;;
open Source_inference;;
let SOURCE_ACTUAL_CACHED_PASS_GEN_INPUTS = prove
 (`!fuel mode exclusive key before p isRec st fe1 q next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)st /\
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec st=INR((fe1,q),next) ==>
   ALL(source_frame 0)(MAP cv_type(source_passFormers q)) /\
   ALL(source_frame(LENGTH(source_passParams q)))(source_passParams q) /\
   ALL(\m.source_majorOpeners m=source_passParams q)(source_passClasses q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\cv.source_frame 0(cv_type cv))(source_passFormers q) /\
   source_fuelRuns(\f.source_checkBlockPass(source_pureKnot mode f)before p isRec)q`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_PASS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `?f.source_checkBlockPass(source_pureKnot mode f)before p isRec=INR q`
   (X_CHOOSE_TAC `f:num`) THENL [ASM_MESON_TAC[SOURCE_FUEL_RUNS];ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[ALL_MAP;o_DEF];ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[SOURCE_PASS_PARAMETER_BINDINGS;SOURCE_BOUND_VARIABLES_FRAME];
    ASM_MESON_TAC[SOURCE_BLOCK_PASS_SEED_WITNESSES;SOURCE_BLOCK_CLASSES_EXACT_OPENERS]]);;
let SOURCE_ACTUAL_CACHED_PASS_GENERATOR_SIMULATION = prove
 (`!fuel mode exclusive key before p isRec block initial fe1 q afterPass fe2 isorts afterCtors out next.
   source_fueledPrefixShape before /\ source_cachedOK mode(source_flattenEnv before)initial /\
   source_actualCachedBlockPass fuel mode exclusive key(source_indexedMake before)p isRec initial=
    INR((fe1,q),afterPass) /\
   source_actualCachedTailEntry fuel mode fe1 q afterPass=INR((fe2,isorts),afterCtors) /\
   source_actualCachedGenRecCheck fuel mode exclusive key fe2(source_passShape q)
    (source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block afterCtors=INR(out,next) ==>
   fe2=source_indexedMake(source_indexedEnv fe2) /\
   source_fullTablesWF(source_indexedEnv fe2) /\
   source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q) /\
   (!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   ?f.source_checkBlockPass(source_pureKnot mode f)before p isRec=INR q /\
    source_checkBlockIdxSorts(source_pureKnot mode f)(source_flattenEnv(source_passEnv q))
     (source_passShape q)(source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR isorts /\
    source_genRecCheck(source_pureKnot mode f)
     (source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q)))
     (source_passShape q)(source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
     (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q) /\
   fe2=source_indexedMake(source_indexedEnv fe2) /\ source_fullTablesWF(source_indexedEnv fe2) /\
   source_envScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_rulesScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_ruleRhsScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_projectionScoped(source_flattenEnv(source_indexedEnv fe2)) /\
   source_cachedOK mode(source_flattenEnv(source_indexedEnv fe2))afterCtors /\
   ?first.source_checkBlockPass(source_pureKnot mode first)before p isRec=INR q /\
    source_checkBlockIdxSorts(source_pureKnot mode first)(source_flattenEnv(source_passEnv q))
     (source_passShape q)(source_zip(source_bs_members(source_passShape q))(source_passFormers q))=INR isorts`
   (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `first:num` STRIP_ASSUME_TAC))))))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TAIL_ENTRY_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_flattenEnv(source_indexedEnv fe2)=
   source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)(source_flattenEnv(source_passEnv q))`
   ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ASSUME `source_indexedEnv fe2=source_fullSetConsts
    (env_consts(source_consBlockCtors(source_bs_nP(source_passShape q))(source_passCtors q)
     (source_flattenEnv(source_passEnv q))))(source_passEnv q)`] THEN
    MATCH_MP_TAC SOURCE_FULL_LIFT_REFINEMENT THEN REWRITE_TAC[SOURCE_CONS_BLOCK_CTORS_TABLES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame 0)(MAP cv_type(source_passFormers q)) /\
   ALL(source_frame(LENGTH(source_passParams q)))(source_passParams q) /\
   ALL(\m.source_majorOpeners m=source_passParams q)(source_passClasses q)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PASS_GEN_INPUTS];ALL_TAC] THEN
  SUBGOAL_THEN `(!nextEnv.source_cachedOK mode nextEnv next) /\ source_cachedResidue next /\
   source_fuelRuns(\f.source_genRecCheck(source_pureKnot mode f)(source_flattenEnv(source_indexedEnv fe2))
    (source_passShape q)(source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_GEN_REC_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_FUEL_RUNS_THREE THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_BLOCK_PASS_MONOTONE;SOURCE_ORIGINAL_BLOCK_IDX_SORTS_MONOTONE;
   SOURCE_ORIGINAL_GEN_REC_MONOTONE;SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[]);;
let source_actual_cached_pass_generator_theorems=[
 "SOURCE_ACTUAL_CACHED_PASS_GEN_INPUTS",SOURCE_ACTUAL_CACHED_PASS_GEN_INPUTS;
 "SOURCE_ACTUAL_CACHED_PASS_GENERATOR_SIMULATION",SOURCE_ACTUAL_CACHED_PASS_GENERATOR_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED PASS GENERATOR VERIFIED] %s\n%!" name)source_actual_cached_pass_generator_theorems;;
