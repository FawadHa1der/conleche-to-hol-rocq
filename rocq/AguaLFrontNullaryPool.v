(** Both real front_init constructors preserve the pool allocation invariant
    and bounds of every existing string record, from their actual call frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaProtectedPool.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLArenaPool AguaLArenaNamePoolBounded AguaLArenaProtectedPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNullaryPool.
Theorem front_anon_pool names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) -> PoolOK(heap state)->NamePoolBounded(heap state)->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  PoolOK(heap final)/\NamePoolBounded(heap final).
Proof.
  intros State Pool Bounded Find Push Lookup Run.
  destruct (state_names _ _ _ State) as [Observed [Store Rest]].
  destruct (nullary_invoke_frame unit word NameKind CAnon tt p fuel name findName pushName growth state
    (nameScratchOpen names) (anonRows (persistentNames names)) (anonRows (scratchNames names)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  split;[eapply protected_pool_ok;[exact Frame|exact Pool]|].
  eapply other_constructor_pool_bounded with(c:=CAnon);[discriminate|exact Frame|exact Bounded].
Qed.
Theorem front_zero_pool names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) -> PoolOK(heap state)->NamePoolBounded(heap state)->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  PoolOK(heap final)/\NamePoolBounded(heap final).
Proof.
  intros State Pool Bounded Find Push Lookup Run.
  destruct (state_levels _ _ _ State) as [Store Rest].
  destruct (nullary_invoke_frame unit word LevelKind CZero tt p fuel name findName pushName growth state
    (levelScratchOpen levels) (zeroRows (persistentLevels levels)) (zeroRows (scratchLevels levels)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  split;[eapply protected_pool_ok;[exact Frame|exact Pool]|].
  eapply other_constructor_pool_bounded with(c:=CZero);[discriminate|exact Frame|exact Bounded].
Qed.
Print Assumptions front_anon_pool.
Print Assumptions front_zero_pool.
End AguaLFrontNullaryPool.
