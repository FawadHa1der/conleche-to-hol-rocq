(** The actual intern push command inherits the checked function footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnNameStores AguaLArenaPackKey AguaLArenaBinaryLevelObservation AguaLArenaPackedInternCode.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnNameStores AguaLArenaPackKey AguaLArenaBinaryLevelObservation AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryPushCallNames.
Local Opaque U W.
Theorem binary_push_call_names names imax p name fuel table state tier d r final :
  NameStores names (heap state) -> U tier<2 ->
  TierLayout (constructorSchema (binaryConstructor imax)) (heap state) tier ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) tier
    (fnvPair (locals state 0) (locals state 1)) (packKey (locals state 0) (locals state 1))=[W 0;W 0;locals state 6;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) table) ->
  step p (exec p fuel) (packedPushCall name tier) state=Ok (r,final) -> r=Normal /\ NameStores names (heap final).
Proof.
  intros Names Tier Layout Probe Lookup; cbn [packedPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 1;locals state 6] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (binary_call_names names imax p name fuel table state tier (locals state 0) (locals state 1) (locals state 6) d values mid
    Tier Names Layout Probe Lookup Call) as All.
  intro Run; injection Run as Signal Output; subst r final; exact (conj eq_refl All).
Qed.
Print Assumptions binary_push_call_names.
End AguaLArenaBinaryPushCallNames.
