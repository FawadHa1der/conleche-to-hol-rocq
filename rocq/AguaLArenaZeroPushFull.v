(** Actual zero interning call statements retain their complete semantic post. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroCallFull.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaLevelStores AguaLArenaZeroFullPost AguaLArenaZeroCallFull.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroPushFull.
Local Opaque U W.
Theorem zero_push_full_persistent N names graph p fuel name growth s d r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap s) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 0) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (zero_call_full_persistent N names graph p name fuel growth s (locals s 4) d values mid
    Stores Built Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Print Assumptions zero_push_full_persistent.
Theorem zero_push_full_scratch N names graph p fuel name growth s d r final :
  LevelStores graph (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap s) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 1) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (zero_call_full_scratch N names graph p name fuel growth s (locals s 4) d values mid
    Stores Built Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.
Print Assumptions zero_push_full_scratch.
End AguaLArenaZeroPushFull.
