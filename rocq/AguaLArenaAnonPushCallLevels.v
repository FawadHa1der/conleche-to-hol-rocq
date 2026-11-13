(** Actual anonymous-name insertion has the whole constructor footprint.
    The missing nullary key forces count zero and rules out growth by execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaAnonCallProtected AguaLArenaLevelStores AguaLArenaLevelStoresProtected AguaLArenaNullaryInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaAnonCallProtected AguaLArenaLevelStores AguaLArenaLevelStoresProtected AguaLArenaNullaryInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAnonPushCallLevels.
Local Opaque U W.
Theorem anon_push_call_levels names p name fuel growth state tier d r final tb :
  LevelStores names (heap state) -> U tier<2 ->
  NullaryTier unit word NameKind (constructorSchema CAnon) (heap state) tier tb ->
  TierLayout (constructorSchema CAnon) (heap state) tier ->
  storeProbe (constructorSchema CAnon) (heap state) tier (fun _=>true) true (W 0) nullaryHash=
    [W 0;W 0;locals state 4;d] ->
  lookup p name=Some (exactNullaryPush 33 34 (W 34) growth) ->
  step p (exec p fuel) (nullaryPushCall name tier) state=Ok (r,final) -> r=Normal /\ LevelStores names (heap final).
Proof.
  intros Names Tier Rel Layout Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 4] state) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  pose proof (anon_call_protected p name fuel growth state tier (locals state 4) d values mid tb
    Tier Rel Layout Probe Lookup Call) as Frame.
  assert (All:LevelStores names (heap mid)).
  { apply level_stores_protected with (c:=CAnon) (m:=heap state); try discriminate; assumption. }
  intro Run; injection Run as Signal Output; subst r final; exact (conj eq_refl All).
Qed.
Print Assumptions anon_push_call_levels.
End AguaLArenaAnonPushCallLevels.
