(** Actual anonymous-name insertion has the whole constructor footprint.
    The missing nullary key forces count zero and rules out growth by execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNullaryInternCode.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode AguaLArenaNullaryCallFootprint
  AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaNameStores AguaLArenaNameStoresProtected AguaLArenaNullaryInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroPushCallNames.
Local Opaque U W.
Theorem zero_call_protected p name fuel growth state tier j d values final tb : U tier<2 ->
  NullaryTier unit word LevelKind (constructorSchema CZero) (heap state) tier tb ->
  TierLayout (constructorSchema CZero) (heap state) tier ->
  storeProbe (constructorSchema CZero) (heap state) tier (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [tier;j] state=Ok (values,final) -> ConstructorFrame CZero (heap state) (heap final).
Proof.
  intros Tier Rel Layout Probe Lookup Run.
  destruct (nullary_call_footprint unit word LevelKind (constructorSchema CZero) tb tt p name fuel growth state tier j d values final
    ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl Rel Layout Probe Lookup Run)
    as [Empty [Values [Output Room]]].
  rewrite Output;apply append_constructor_frame;exact Tier.
Qed.
Print Assumptions zero_call_protected.
Theorem zero_push_call_names names p name fuel growth state tier d r final tb :
  NameStores names (heap state) -> U tier<2 ->
  NullaryTier unit word LevelKind (constructorSchema CZero) (heap state) tier tb ->
  TierLayout (constructorSchema CZero) (heap state) tier ->
  storeProbe (constructorSchema CZero) (heap state) tier (fun _=>true) true (W 0) nullaryHash=
    [W 0;W 0;locals state 4;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryPushCall name tier) state=Ok (r,final) -> r=Normal /\ NameStores names (heap final).
Proof.
  intros Names Tier Rel Layout Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 4] state) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  pose proof (zero_call_protected p name fuel growth state tier (locals state 4) d values mid tb
    Tier Rel Layout Probe Lookup Call) as Frame.
  assert (All:NameStores names (heap mid)).
  { apply name_stores_protected with (c:=CZero) (m:=heap state); try discriminate; assumption. }
  intro Run; injection Run as Signal Output; subst r final; exact (conj eq_refl All).
Qed.
Print Assumptions zero_push_call_names.
End AguaLArenaZeroPushCallNames.
