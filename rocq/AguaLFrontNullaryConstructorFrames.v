(** Derive both actual initializer constructor footprints from complete stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLFrontExprReady AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaNullaryInvokeFrame
  AguaLArenaNameGraph AguaLArenaLevelGraph AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout AguaLFrontExprReady AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNullaryConstructorFrames.
Theorem front_anon_frame names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) ->
  lookup p findName=Some (exactNullaryFind 34) ->
  lookup p pushName=Some (exactNullaryPush 33 34 (W 34) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  ConstructorFrame CAnon (heap state)(heap final).
Proof.
  intros State Find Push Lookup Run.
  destruct (state_names _ _ _ State) as [Observed [Store Rest]].
  destruct (nullary_invoke_frame unit word NameKind CAnon tt p fuel name findName pushName growth state
    (nameScratchOpen names) (anonRows (persistentNames names)) (anonRows (scratchNames names)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  exact Frame.
Qed.
Theorem front_zero_frame names levels p fuel name findName pushName growth state values final :
  NameLevelState names levels (heap state) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok(values,final) ->
  ConstructorFrame CZero (heap state)(heap final).
Proof.
  intros State Find Push Lookup Run.
  destruct (state_levels _ _ _ State) as [Store Rest].
  destruct (nullary_invoke_frame unit word LevelKind CZero tt p fuel name findName pushName growth state
    (levelScratchOpen levels) (zeroRows (persistentLevels levels)) (zeroRows (scratchLevels levels)) values final
    ltac:(intros [];reflexivity) eq_refl Store Find Push Lookup Run) as [_ [value [Values Frame]]].
  exact Frame.
Qed.
Print Assumptions front_anon_frame.
Print Assumptions front_zero_frame.
End AguaLFrontNullaryConstructorFrames.
