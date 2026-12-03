(** Exact pinned staged-program entry points, discharging every literal
    lookup and the actual hasParam tag table. This is partial correctness
    of successful L-interpreter calls with the incoming full typed/physical
    invariant. It does not assert total execution, global reachable CoreS
    or native x64 execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable
 AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaLevelColumnPushInvoke AguaLArenaPairColumnPushInvoke
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaTypedState AguaLArenaTypedLevelInternState
 AguaLTypedLevelIntern AguaCheckerSourceProgram AguaCheckerSourceData AguaCheckerKeyedFind
 AguaCheckerWordPush AguaCheckerLevelColumnPush AguaCheckerPairColumnPush
 AguaCheckerWordIntern AguaCheckerLevelIntern AguaCheckerPairLevelIntern AguaCheckerLevelGraph.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaLevelColumnPushInvoke AguaLArenaPairColumnPushInvoke AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations AguaLArenaTypedNameProjection AguaLArenaTypedLevelProjection AguaLArenaTypedLevelWF AguaLArenaTypedLevelInternAppend AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaTypedState AguaLArenaTypedLevelInternState AguaLTypedLevelIntern.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLTypedLevelInternLoaded.
Local Opaque AguaCheckerSourceProgram.

Theorem intern_param hashes st rank n fuel s values final :
 LWFAt hashes st rank -> LViewOK st(LParamView n) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_param"[encode n]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LParamView n)s values final.
Proof.
 intros WF Valid Numbers Names Stores Run.
 exact(param_actual hashes st rank n AguaCheckerSourceProgram fuel
  "intern_param" "param_find" "param_push"(W 268435456)(W 2415919104)s values final
  WF Valid Numbers Names Stores ltac:(split;reflexivity)
  checker_param_find_keyed_lookup checker_param_push_complete_lookup checker_intern_param_complete_lookup Run).
Qed.
Theorem intern_param_am hashes a rank n fuel s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LViewOK(eLevels(arenaStore a))(LParamView n) ->
 NStoreNumbersFit(lNames(eLevels(arenaStore a))) ->
 NameStores(nStoreGraph(lNames(eLevels(arenaStore a))))(heap s) ->
 LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_param"[encode n]s=Ok(values,final) ->
 ConcreteLevelIntern hashes(eLevels(arenaStore a))rank(LParamView n)s values final /\
 internLNode hashes(LParamView n)a=ArenaOK(levelInternHandle hashes(eLevels(arenaStore a))(LParamView n),
  withArenaLevels a(levelInternAfter hashes(eLevels(arenaStore a))(LParamView n))).
Proof.
 intros WF Valid Numbers Names Stores Run.
 pose proof(intern_param hashes(eLevels(arenaStore a))rank n fuel s values final
  WF Valid Numbers Names Stores Run)as Result.
 split;[exact Result|exact(concrete_intern_am hashes(eLevels(arenaStore a))rank(LParamView n)s values final a Result eq_refl)].
Qed.

Lemma succ_push_lookup : lookup AguaCheckerSourceProgram "succ_push"=Some(completeLevelColumnPush(constructorSchema CSucc)55 arenaTagTable).
Proof. rewrite <-checker_arena_tag_table_exact;exact checker_succ_push_complete_lookup. Qed.

Theorem intern_succ hashes st rank u fuel s values final :
 LWFAt hashes st rank -> LViewOK st(LSuccView u) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_succ"[encode u]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LSuccView u)s values final.
Proof.
 intros WF Valid Numbers Names Stores Run.
 exact(succ_actual hashes st rank u AguaCheckerSourceProgram fuel
  "intern_succ" "succ_find" "succ_push"(W 67108864)(W 2214592512)s values final
  WF Valid Numbers Names Stores ltac:(split;reflexivity)
  checker_succ_find_keyed_lookup succ_push_lookup checker_intern_succ_complete_lookup Run).
Qed.
Theorem intern_succ_am hashes a rank u fuel s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LViewOK(eLevels(arenaStore a))(LSuccView u) ->
 NStoreNumbersFit(lNames(eLevels(arenaStore a))) ->
 NameStores(nStoreGraph(lNames(eLevels(arenaStore a))))(heap s) ->
 LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_succ"[encode u]s=Ok(values,final) ->
 ConcreteLevelIntern hashes(eLevels(arenaStore a))rank(LSuccView u)s values final /\
 internLNode hashes(LSuccView u)a=ArenaOK(levelInternHandle hashes(eLevels(arenaStore a))(LSuccView u),
  withArenaLevels a(levelInternAfter hashes(eLevels(arenaStore a))(LSuccView u))).
Proof.
 intros WF Valid Numbers Names Stores Run.
 pose proof(intern_succ hashes(eLevels(arenaStore a))rank u fuel s values final
  WF Valid Numbers Names Stores Run)as Result.
 split;[exact Result|exact(concrete_intern_am hashes(eLevels(arenaStore a))rank(LSuccView u)s values final a Result eq_refl)].
Qed.

Lemma max_push_lookup : lookup AguaCheckerSourceProgram "max_push"=Some(completePairColumnPush(constructorSchema CMax)56 arenaTagTable).
Proof. rewrite <-checker_arena_tag_table_exact;exact checker_max_push_complete_lookup. Qed.

Theorem intern_max hashes st rank u v fuel s values final :
 LWFAt hashes st rank -> LViewOK st(LMaxView u v) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_max"[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LMaxView u v)s values final.
Proof.
 intros WF Valid Numbers Names Stores Run.
 exact(max_actual hashes st rank u v AguaCheckerSourceProgram fuel
  "intern_max" "max_find" "max_push"(W 134217728)(W 2281701376)s values final
  WF Valid Numbers Names Stores ltac:(split;reflexivity)
  checker_max_find_keyed_lookup max_push_lookup checker_intern_max_complete_lookup Run).
Qed.
Theorem intern_max_am hashes a rank u v fuel s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LViewOK(eLevels(arenaStore a))(LMaxView u v) ->
 NStoreNumbersFit(lNames(eLevels(arenaStore a))) ->
 NameStores(nStoreGraph(lNames(eLevels(arenaStore a))))(heap s) ->
 LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_max"[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes(eLevels(arenaStore a))rank(LMaxView u v)s values final /\
 internLNode hashes(LMaxView u v)a=ArenaOK(levelInternHandle hashes(eLevels(arenaStore a))(LMaxView u v),
  withArenaLevels a(levelInternAfter hashes(eLevels(arenaStore a))(LMaxView u v))).
Proof.
 intros WF Valid Numbers Names Stores Run.
 pose proof(intern_max hashes(eLevels(arenaStore a))rank u v fuel s values final
  WF Valid Numbers Names Stores Run)as Result.
 split;[exact Result|exact(concrete_intern_am hashes(eLevels(arenaStore a))rank(LMaxView u v)s values final a Result eq_refl)].
Qed.

Lemma imax_push_lookup : lookup AguaCheckerSourceProgram "imax_push"=Some(completePairColumnPush(constructorSchema CIMax)57 arenaTagTable).
Proof. rewrite <-checker_arena_tag_table_exact;exact checker_imax_push_complete_lookup. Qed.

Theorem intern_imax hashes st rank u v fuel s values final :
 LWFAt hashes st rank -> LViewOK st(LIMaxView u v) -> NStoreNumbersFit(lNames st) ->
 NameStores(nStoreGraph(lNames st))(heap s) -> LevelStores(lStoreGraph st)(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_imax"[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes st rank(LIMaxView u v)s values final.
Proof.
 intros WF Valid Numbers Names Stores Run.
 exact(imax_actual hashes st rank u v AguaCheckerSourceProgram fuel
  "intern_imax" "imax_find" "imax_push"(W 201326592)(W 2348810240)s values final
  WF Valid Numbers Names Stores ltac:(split;reflexivity)
  checker_imax_find_keyed_lookup imax_push_lookup checker_intern_imax_complete_lookup Run).
Qed.
Theorem intern_imax_am hashes a rank u v fuel s values final :
 LWFAt hashes(eLevels(arenaStore a))rank -> LViewOK(eLevels(arenaStore a))(LIMaxView u v) ->
 NStoreNumbersFit(lNames(eLevels(arenaStore a))) ->
 NameStores(nStoreGraph(lNames(eLevels(arenaStore a))))(heap s) ->
 LevelStores(lStoreGraph(eLevels(arenaStore a)))(heap s) ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_imax"[encode u;encode v]s=Ok(values,final) ->
 ConcreteLevelIntern hashes(eLevels(arenaStore a))rank(LIMaxView u v)s values final /\
 internLNode hashes(LIMaxView u v)a=ArenaOK(levelInternHandle hashes(eLevels(arenaStore a))(LIMaxView u v),
  withArenaLevels a(levelInternAfter hashes(eLevels(arenaStore a))(LIMaxView u v))).
Proof.
 intros WF Valid Numbers Names Stores Run.
 pose proof(intern_imax hashes(eLevels(arenaStore a))rank u v fuel s values final
  WF Valid Numbers Names Stores Run)as Result.
 split;[exact Result|exact(concrete_intern_am hashes(eLevels(arenaStore a))rank(LIMaxView u v)s values final a Result eq_refl)].
Qed.

End AguaLTypedLevelInternLoaded.
Print Assumptions AguaLTypedLevelInternLoaded.intern_param_am.
Print Assumptions AguaLTypedLevelInternLoaded.intern_succ_am.
Print Assumptions AguaLTypedLevelInternLoaded.intern_max_am.
Print Assumptions AguaLTypedLevelInternLoaded.intern_imax_am.
