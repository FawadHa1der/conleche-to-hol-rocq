(** The actual intern push command inherits the checked function footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnNameStores.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaProtectedObservations AguaLArenaWordCallProtected AguaLArenaNameStores AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnNameStores.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccPushCallNames.
Local Opaque U W.
Theorem succ_push_call_names names p name fuel table state tier d r final :
  NameStores names (heap state) -> U tier<2 ->
  TierLayout (constructorSchema CSucc) (heap state) tier ->
  keyedProbe 7 (heap state) tier (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;locals state 5;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 table) ->
  step p (exec p fuel) (wordPushCall name tier) state=Ok (r,final) ->
  r=Normal /\ NameStores names (heap final).
Proof.
  intros Names Tier Layout Probe Lookup; cbn [wordPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [tier;locals state 0;locals state 5] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  pose proof (succ_call_names names p name fuel table state tier (locals state 0) (locals state 5) d values mid
    Tier Names Layout Probe Lookup Call) as All.
  intro Run; injection Run as Signal Output; subst r final; exact (conj eq_refl All).
Qed.
Print Assumptions succ_push_call_names.
End AguaLArenaSuccPushCallNames.
