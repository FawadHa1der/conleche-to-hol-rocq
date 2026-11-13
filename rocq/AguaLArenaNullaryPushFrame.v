(** Exact nullary push-call footprint. A genuine missing nullary record
    forces zero count, so this theorem does not restrict the supplied growth body. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode
  AguaLArenaNullaryCallFootprint AguaLArenaNullaryInternCode AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaNullaryPushCode
  AguaLArenaNullaryCallFootprint AguaLArenaNullaryInternCode AguaLArenaProtectedObservations AguaLArenaProtectedAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushFrame.
Local Opaque U W.
Theorem nullary_push_call_frame A D kind c tb (key:A) p name fuel growth state tier d signal final :
  (forall a,a=key) -> recordWidth (constructorSchema c)=W 1 -> U tier<2 ->
  NullaryTier A D kind (constructorSchema c) (heap state) tier tb ->
  TierLayout (constructorSchema c) (heap state) tier ->
  storeProbe (constructorSchema c) (heap state) tier (fun _=>true) true (W 0) nullaryHash=
    [W 0;W 0;locals state 4;d] ->
  lookup p name=Some (exactNullaryPush (recordArray (constructorSchema c)) (slotArray (constructorSchema c))
    (countAddress (constructorSchema c)) growth) ->
  step p (exec p fuel) (nullaryPushCall name tier) state=Ok(signal,final) ->
  signal=Normal /\ locals final 3=W 0 /\ ConstructorFrame c (heap state) (heap final).
Proof.
  intros Unique Width Tier Relation Layout Probe Lookup;cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 4] state) as [[values mid]|error] eqn:Call;
    cbn [bind];[|discriminate].
  destruct (nullary_call_footprint A D kind (constructorSchema c) tb key p name fuel growth state tier (locals state 4) d values mid
    Unique (constructor_schema_wf c) Width Relation Layout Probe Lookup Call) as [Empty [Values [Output Room]]].
  subst values;intro Run;injection Run as Signal Final;subst signal final.
  split;[reflexivity|split;[reflexivity|]].
  change (ConstructorFrame c (heap state) (heap mid));rewrite Output;apply append_constructor_frame;exact Tier.
Qed.
Print Assumptions nullary_push_call_frame.
End AguaLArenaNullaryPushFrame.
