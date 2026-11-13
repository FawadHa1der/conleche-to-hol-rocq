(** The actual string-name insertion statement preserves every complete
    level store through its record, hash-table and optional growth writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringCallProtected
  AguaLArenaLevelStores AguaLArenaLevelStoresProtected.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaNameStringRelation AguaLArenaStringPushCode AguaLArenaStringInternCode AguaLArenaStringCallProtected
  AguaLArenaLevelStores AguaLArenaLevelStoresProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushLevels.
Local Opaque U W.
Theorem string_push_levels levels p name fuel state tier d r final :
  LevelStores levels (heap state) -> U tier<2 -> TierLayout (constructorSchema CStr) (heap state) tier ->
  nameStringProbe (heap state) tier (locals state 0) (locals state 1) (locals state 2)=[W 0;W 0;locals state 7;d] ->
  lookup p name=Some completeStringPush ->
  step p (exec p fuel) (stringPushCall name tier) state=Ok (r,final) -> r=Normal /\ LevelStores levels (heap final).
Proof.
  intros Levels Tier Layout Probe Lookup; cbn [stringPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 2;locals state 3;locals state 7] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (string_call_protected p name fuel state tier (locals state 0) (locals state 1) (locals state 2) (locals state 3) (locals state 7) d values mid
    Tier Layout Probe Lookup Call) as Frame.
  assert (After:LevelStores levels (heap mid)).
  { eapply level_stores_protected with (c:=CStr); try discriminate; eassumption. }
  intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|exact After].
Qed.
Print Assumptions string_push_levels.
End AguaLArenaStringPushLevels.
