(* Complete accepted-block fresh-chain propagation. It observes literal
   guards and updates, including tables for recursive or erased members,
   and requires neither semantic prefix scope nor cached-core simulation. *)
open Con_leche;;
open Source_actual_cached_fresh_constructors;;
open Source_actual_cached_fresh_recursors;;
open Source_actual_cached_tables;;
open Source_actual_cached_block_tail;;
open Source_actual_cached_tail_entry;;
open Source_actual_cached_block_pass;;
open Source_cached_calls;;
open Source_cached_control;;
open Source_cached_install_guards;;
open Source_indexed_env;;
open Source_indexed_push_chain;;
open Source_split_run_prefix;;
open Source_split_geometry;;
open Source_split_table_fresh;;
open Source_block_iota_scopes;;
open Source_block_pass_records;;
open Source_table_records;;
open Source_block_shape;;
open Source_inference;;
open Source_declaration_checks;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_TABLES_FRESH = prove
 (`!entries exclusive key before fe p st out next.
   source_indexedPushChain before fe /\
   ALL(\entry.source_fullFind before(cv_name(source_ms_cvT(FST entry)))=NONE)entries /\
   source_actualCachedBlockTables entries exclusive key p fe st=INR(out,next) ==>
   source_indexedPushChain before out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?after.out=source_indexedMake after /\
   source_checkBlockTables p entries(source_indexedEnv fe)=INR after`
    (X_CHOOSE_THEN `after:source_full_env` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_INDEXED_CHAIN_CANONICAL;SOURCE_ACTUAL_CACHED_BLOCK_TABLES_CANONICAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_splitFullTail(source_indexedEnv fe)after /\
   source_splitTableTail before(source_indexedEnv fe)after /\
   source_fullConsts after=source_fullConsts(source_indexedEnv fe)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_TABLES_TAIL;SOURCE_SPLIT_TABLES_FRESH;SOURCE_BLOCK_TABLES_CONSTANTS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_INDEXED_CHAIN_MAKE;SOURCE_SPLIT_EXTENDS] THEN
  ASM_MESON_TAC[SOURCE_INDEXED_PUSH_CHAIN;SOURCE_SPLIT_EXTENDS;
    SOURCE_SPLIT_FULL_TAIL_TRANS;SOURCE_SPLIT_TABLE_TAIL_TRANS]);;
let SOURCE_ACTUAL_CACHED_BLOCK_TAIL_FRESH = prove
 (`!fuel mode exclusive key before fe p isRec block initial fe1 q afterPass result next.
   source_indexedPushChain before fe /\ source_nameNodup(source_memberNames p) /\
   source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\
   source_actualCachedBlockPass fuel mode exclusive key fe p isRec initial=INR((fe1,q),afterPass) /\
   source_actualCachedBlockTail fuel mode exclusive key block fe1 q afterPass=INR(result,next) ==>
   source_indexedPushChain before result`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?fe2 isorts afterCtors rows afterRules.
   fe2=source_indexedConsBlockCtors(source_passCtors q)(source_bs_nP(source_passShape q))fe1 /\
   source_actualCachedTailEntry fuel mode fe1 q afterPass=INR((fe2,isorts),afterCtors) /\
   source_actualCachedGenRecCheck fuel mode exclusive key fe2(source_passShape q)
    (source_blockNestedBit(source_passShape q)(source_passKinds q))(source_passParams q)
    (source_passTable q)(source_passReading q)(source_passClasses q)(source_passFormers q)block afterCtors=
     INR(rows,afterRules) /\
   source_actualCachedBlockTables
    (source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q)))
    exclusive key(source_passShape q)
    (source_indexedPushAll(source_blockRecInfosTF rows(source_indexedFind fe2)(source_passShape q)0)fe2)
     afterRules=INR(result,next)`
    (X_CHOOSE_THEN `fe2:source_indexed_env`(X_CHOOSE_THEN `isorts:(klevel list)list`
     (X_CHOOSE_THEN `afterCtors:source_cached_state`
      (X_CHOOSE_THEN `rows:(constant_val#source_target_major#kexpr list)list`
       (X_CHOOSE_THEN `afterRules:source_cached_state` STRIP_ASSUME_TAC))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TAIL;SOURCE_ACTUAL_CACHED_TAIL_ENTRY;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;LET_DEF;LET_END_DEF;PAIR;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedPushChain before fe2 /\
   ALL(\ms.source_fullFind before(cv_name(source_ms_cvT ms))=NONE)
    (source_bs_members(source_passShape q))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_PASS_CTOR_PUSHES_FRESH];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedPushChain before
   (source_indexedPushAll(source_blockRecInfosTF rows(source_indexedFind fe2)(source_passShape q)0)fe2)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_STORED_RECS_FRESH];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_ACTUAL_CACHED_TABLES_FRESH THEN
  MAP_EVERY EXISTS_TAC[
   `source_zip(source_bs_members(source_passShape q))(source_zip(source_passCtors q)(source_passSorts q))`;
   `exclusive:kexpr->bool`;`key:kexpr->num->num`;
   `source_indexedPushAll(source_blockRecInfosTF rows(source_indexedFind fe2)(source_passShape q)0)fe2`;
   `source_passShape q`;`afterRules:source_cached_state`;`next:source_cached_state`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_SPLIT_ZIP_FRESH THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_CHECK_BLOCK_FRESH = prove
 (`!fuel mode exclusive key before fe block p st result next.
   source_indexedPushChain before fe /\
   source_actualCachedCheckBlock fuel mode exclusive key fe block p st=INR(result,next) ==>
   source_indexedPushChain before result`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_nameNodup(MAP(\c.cv_name(FST c))(source_allCtors p)) /\
   source_nameNodup(source_memberNames p) /\ ?fe1 q afterPass.
   source_actualCachedBlockPass fuel mode exclusive key fe p(source_blockRawRec p)(source_cachedFlushed st)=
    INR((fe1,q),afterPass) /\
   source_actualCachedBlockTail fuel mode exclusive key block fe1 q afterPass=INR(result,next)`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CHECK_BLOCK;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_FLUSH_RUN;SOURCE_GUARD_RUN;PAIR;FST;SND];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_BLOCK_TAIL_FRESH]);;
let source_actual_cached_fresh_block_theorems=[
 "SOURCE_ACTUAL_CACHED_TABLES_FRESH",SOURCE_ACTUAL_CACHED_TABLES_FRESH;
 "SOURCE_ACTUAL_CACHED_BLOCK_TAIL_FRESH",SOURCE_ACTUAL_CACHED_BLOCK_TAIL_FRESH;
 "SOURCE_ACTUAL_CACHED_CHECK_BLOCK_FRESH",SOURCE_ACTUAL_CACHED_CHECK_BLOCK_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED FRESH BLOCK VERIFIED] %s\n%!" name)source_actual_cached_fresh_block_theorems;;
