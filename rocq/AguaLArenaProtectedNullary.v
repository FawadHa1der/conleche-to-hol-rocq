(** A nullary logical table is unaffected by writes confined to any other
    constructor; all semantic record/hash/key conditions are discharged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaNullaryAppend
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedNullary.
Local Opaque U W add sub mul.
Theorem protected_nullary_tier A D c d m m' t tb : c<>d -> U t<2 -> ConstructorFrame c m m' ->
  NullaryTier A D (constructorKind d) (constructorSchema d) m t tb ->
  NullaryTier A D (constructorKind d) (constructorSchema d) m' t tb.
Proof.
  intros Different T Frame [Count [Cap [Room [Records [Forward [Back [Bounds [Keys Reach]]]]]]]].
  assert (CountEq:count (constructorSchema d) m' t=count (constructorSchema d) m t)
    by (apply protected_constructor_count with (c:=c); assumption).
  assert (Arrays:words m' (tierA (recordArray (constructorSchema d)) t)=words m (tierA (recordArray (constructorSchema d)) t))
    by (exact (proj1 (protected_constructor_arrays c d m m' t Different Frame))).
  assert (N:slotCount (slotArray (constructorSchema d)) m' t=slotCount (slotArray (constructorSchema d)) m t).
  { unfold slotCount,readWord; rewrite (proj2 (protected_constructor_arrays c d m m' t Different Frame)); reflexivity. }
  assert (Slots:forall j,slotValue (constructorSchema d) m' t j=slotValue (constructorSchema d) m t j)
    by (intro; exact (proj1 (protected_constructor_slot c d m m' t j Different Frame))).
  assert (Key:forall j,slotKey (constructorSchema d) m' t j=slotKey (constructorSchema d) m t j)
    by (intro; exact (proj2 (protected_constructor_slot c d m m' t j Different Frame))).
  unfold NullaryTier,TierRelation; rewrite CountEq,Arrays; split; [exact Count|split; [exact Cap|split; [exact Room|]]].
  split; [intros; exact I|split; [exact Forward|split; [exact Back|]]].
  unfold SlotsOK; rewrite N; split.
  - intros j J; rewrite Slots; apply Bounds; exact J.
  - split.
    + intros j J Live; rewrite Slots in Live; rewrite Key; apply Keys; assumption.
    + intros i Bound; destruct (Reach i Bound) as [e [At Before]]; exists e; split.
      * rewrite Slots; exact At.
      * intros l L; rewrite Slots; exact (Before l L).
Qed.
Theorem protected_nullary_store A D c d m m' on persistent scratch : c<>d -> ConstructorFrame c m m' ->
  NullaryStore A D (constructorKind d) (constructorSchema d) m on persistent scratch ->
  NullaryStore A D (constructorKind d) (constructorSchema d) m' on persistent scratch.
Proof.
  intros Different Frame [[Room Base] [Open [Persistent [Scratch [Low High]]]]]; unfold NullaryStore,StoreRelation.
  split; [split; [rewrite (frame_sizes _ _ _ _ _ Frame); exact Room|rewrite (protected_generation c m m' Frame); exact Base]|].
  split; [rewrite (protected_open c m m' Frame); exact Open|].
  split; [apply protected_nullary_tier with (c:=c) (m:=m); try assumption; rewrite zero_unsigned; lia|].
  split; [apply protected_nullary_tier with (c:=c) (m:=m); try assumption; rewrite one_unsigned; lia|].
  split; apply protected_constructor_layout with (c:=c) (m:=m); assumption.
Qed.
Print Assumptions protected_nullary_store.
End AguaLArenaProtectedNullary.
