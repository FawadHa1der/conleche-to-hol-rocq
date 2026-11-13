(** The actual numeric-name insertion statement preserves every complete
    level store through its record, hash-table and optional growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaPackedInternCode AguaLArenaNumberCallProtected
  AguaLArenaLevelStores AguaLArenaLevelStoresProtected.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameNumberRelation AguaLArenaNumberPushCode AguaLArenaPackedInternCode AguaLArenaNumberCallProtected
  AguaLArenaLevelStores AguaLArenaLevelStoresProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushLevels.
Local Opaque U W.
Theorem number_push_levels levels p name fuel state tier d r final :
  LevelStores levels (heap state) -> U tier<2 -> TierLayout (constructorSchema CNum) (heap state) tier ->
  nameNumberProbe (heap state) tier (locals state 0) (locals state 1)=[W 0;W 0;locals state 6;d] ->
  lookup p name=Some completeNumberPush ->
  step p (exec p fuel) (packedPushCall name tier) state=Ok (r,final) -> r=Normal /\ LevelStores levels (heap final).
Proof.
  intros Levels Tier Layout Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 6] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (number_call_protected p name fuel state tier (locals state 0) (locals state 1) (locals state 6) d values mid
    Tier Layout Probe Lookup Call) as Frame.
  assert (After:LevelStores levels (heap mid)).
  { eapply level_stores_protected with (c:=CNum); try discriminate; eassumption. }
  intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|exact After].
Qed.
Print Assumptions number_push_levels.
End AguaLArenaNumberPushLevels.
