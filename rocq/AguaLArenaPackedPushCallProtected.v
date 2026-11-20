(** The actual intern push command inherits the checked function footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackKey
  AguaLArenaProtectedObservations AguaLArenaPackedCallProtected.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaPackedPushInvoke AguaLArenaPackedInternCode AguaLArenaPackKey
  AguaLArenaProtectedObservations AguaLArenaPackedCallProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedPushCallProtected.
Local Opaque U W.
Theorem packed_push_call_protected c p name fuel state tier d r final :
  recordWidth (constructorSchema c)=W 1 -> U tier<2 ->
  TierLayout (constructorSchema c) (heap state) tier ->
  keyedProbe (slotArray (constructorSchema c)) (heap state) tier
    (fnvPair (locals state 0)(locals state 1))(packKey(locals state 0)(locals state 1))=[W 0;W 0;locals state 6;d] ->
  lookup p name=Some (completePackedPush (constructorSchema c)) ->
  step p (exec p fuel) (packedPushCall name tier) state=Ok (r,final) ->
  r=Normal /\ ConstructorFrame c (heap state) (heap final).
Proof.
  intros Width Tier Layout Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 6] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (packed_call_protected p name fuel c state tier (locals state 0)(locals state 1) (locals state 6) d values mid
    Width Tier Layout Probe Lookup Call) as Frame.
  intro Run; injection Run as Signal Output; subst r final; exact (conj eq_refl Frame).
Qed.
Print Assumptions packed_push_call_protected.
End AguaLArenaPackedPushCallProtected.
