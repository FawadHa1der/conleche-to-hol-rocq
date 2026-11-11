(** Other empty constructor stores retain their full logical relation even
    when their record/key predicates inspect arbitrary arena memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory
  AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedEmptyStore.
Local Opaque U W.
Theorem protected_empty_tier A D c d eq R hash KP m m' t : c<>d -> U t<2 -> ConstructorFrame c m m' ->
  TierRelation A D (constructorKind d) (constructorSchema d) eq R hash KP m t (empty A (handle (constructorKind d)) D) ->
  TierRelation A D (constructorKind d) (constructorSchema d) eq R hash KP m' t (empty A (handle (constructorKind d)) D).
Proof.
  intros Different T Frame [Count [_ [_ [_ [_ [_ [Bounds Rest]]]]]]].
  cbn [empty nodes List.length] in Count,Bounds; apply tier_relation_empty.
  - apply U_injective; rewrite zero_unsigned,(protected_constructor_count c d m m' t Different T Frame); exact Count.
  - intros j J; unfold slotCount,readWord in J; rewrite (proj2 (protected_constructor_arrays c d m m' t Different Frame)) in J.
    rewrite (proj1 (protected_constructor_slot c d m m' t j Different Frame)).
    apply U_injective; rewrite zero_unsigned; pose proof (U_range (slotValue (constructorSchema d) m t j));
      pose proof (Bounds j J); lia.
Qed.
Theorem protected_empty_store A D c d eq R hash KP m m' on : c<>d -> ConstructorFrame c m m' ->
  StoreRelation A D (constructorKind d) (constructorSchema d) eq R hash KP m on
    (empty A (handle (constructorKind d)) D) (empty A (handle (constructorKind d)) D) ->
  StoreRelation A D (constructorKind d) (constructorSchema d) eq R hash KP m' on
    (empty A (handle (constructorKind d)) D) (empty A (handle (constructorKind d)) D).
Proof.
  intros Different Frame [[Room Base] [Open [Persistent [Scratch [Low High]]]]]; unfold StoreRelation.
  split; [split; [rewrite (frame_sizes _ _ _ _ _ Frame); exact Room|rewrite (protected_generation c m m' Frame); exact Base]|].
  split; [rewrite (protected_open c m m' Frame); exact Open|].
  split; [apply protected_empty_tier with (c:=c) (m:=m); try assumption; rewrite zero_unsigned; lia|].
  split; [apply protected_empty_tier with (c:=c) (m:=m); try assumption; rewrite one_unsigned; lia|].
  split; apply protected_constructor_layout with (c:=c) (m:=m); assumption.
Qed.
Print Assumptions protected_empty_store.
End AguaLArenaProtectedEmptyStore.
