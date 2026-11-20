(** Actual anonymous-name and zero-level calls preserve the expression arena
    and concrete expression source table, using their derived call footprints. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLFrontExprReady.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLFrontExprReady.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNullaryExprReady.
Theorem front_anon_expr_ready expressions handles names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) -> ExprReady expressions handles(heap state)->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  ExprReady expressions handles(heap final).
Proof.
  intros State Ready Find Push Lookup Run.
  destruct (state_names _ _ _ State) as [Observed [Store Rest]].
  destruct (nullary_invoke_frame unit word NameKind CAnon tt p fuel name findName pushName growth state
    (nameScratchOpen names) (anonRows (persistentNames names)) (anonRows (scratchNames names)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  eapply expr_ready_constructor with(c:=CAnon);[discriminate|exact Frame|exact Ready].
Qed.
Theorem front_zero_expr_ready expressions handles names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) -> ExprReady expressions handles(heap state)->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  ExprReady expressions handles(heap final).
Proof.
  intros State Ready Find Push Lookup Run.
  destruct (state_levels _ _ _ State) as [Store Rest].
  destruct (nullary_invoke_frame unit word LevelKind CZero tt p fuel name findName pushName growth state
    (levelScratchOpen levels) (zeroRows (persistentLevels levels)) (zeroRows (scratchLevels levels)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  eapply expr_ready_constructor with(c:=CZero);[discriminate|exact Frame|exact Ready].
Qed.
Print Assumptions front_anon_expr_ready.
Print Assumptions front_zero_expr_ready.
End AguaLFrontNullaryExprReady.
