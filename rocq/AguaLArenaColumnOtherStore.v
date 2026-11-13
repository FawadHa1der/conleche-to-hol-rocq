(** The real column-push footprint determines all observations needed by
    another complete store; its controls are unchanged after the record append. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreObservation
  AguaLArenaConstructorSeparation.
Import AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaStoreObservation AguaLArenaConstructorSeparation.
Unset Implicit Arguments.
Module AguaLArenaColumnOtherStore.
Theorem column_other_store_observation c d col m mf : c<>d -> col<>1%nat ->
  recordArray (constructorSchema d)<>col -> slotArray (constructorSchema d)<>col ->
  (forall a,arr a<>col -> arr a<>slotArray (constructorSchema c) -> words mf a=words m a) ->
  StoreObservation (constructorSchema d) m mf.
Proof.
  intros Different C R S Frame; destruct (constructor_arrays_distinct c d Different) as [RR [RS [SR SS]]].
  split.
  - apply Frame; cbn [arr tier0]; [congruence|].
    pose proof (constructor_slot_not_ctl c); congruence.
  - intro t; split; apply Frame; cbn [arr tierA]; congruence.
Qed.
Theorem column_other_metadata c own col m mf : col<>own -> col<>slotArray (constructorSchema c) ->
  (forall a,arr a<>own -> arr a<>slotArray (constructorSchema c) -> words mf a=words m a) ->
  forall t,words mf (tierA col t)=words m (tierA col t).
Proof. intros O S Frame t; apply Frame; exact O || exact S. Qed.
Print Assumptions column_other_store_observation.
End AguaLArenaColumnOtherStore.
