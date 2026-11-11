(** Actual checked source effects preserve every other constructor's physical
    fields, counters, probe slots and layout, plus the global arena controls. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaRelation AguaLArenaAppendFrames AguaLArenaConstructorSeparation AguaLArenaProtectedMemory.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaRelation AguaLArenaAppendFrames AguaLArenaConstructorSeparation AguaLArenaProtectedMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedObservations.
Definition ConstructorFrame c m m' := StoreFrame (recordArray (constructorSchema c))
  (slotArray (constructorSchema c)) (countAddress (constructorSchema c)) m m'.
Local Opaque U W add mul.
Theorem protected_constructor_arrays c d m m' t : c<>d -> ConstructorFrame c m m' ->
  words m' (tierA (recordArray (constructorSchema d)) t)=words m (tierA (recordArray (constructorSchema d)) t) /\
  words m' (tierA (slotArray (constructorSchema d)) t)=words m (tierA (slotArray (constructorSchema d)) t).
Proof.
  intros Different Frame; destruct (constructor_arrays_distinct c d Different) as [RR [RS [SR SS]]].
  split; apply (frame_arrays _ _ _ _ _ Frame); cbn [tierA arr]; try congruence;
    intro Same; apply (f_equal arr) in Same; cbn [tierA tier0 arr] in Same.
  - exact (records_ctl_distinct _ (constructor_schema_wf d) Same).
  - exact (slots_ctl_distinct _ (constructor_schema_wf d) Same).
Qed.
Theorem protected_constructor_count c d m m' t : c<>d -> U t<2 -> ConstructorFrame c m m' ->
  count (constructorSchema d) m' t=count (constructorSchema d) m t.
Proof.
  intros Different T Frame; unfold count; apply (frame_control _ _ _ _ _ Frame).
  - pose proof (constructor_counters_distinct c d (W 0) t Different ltac:(rewrite zero_unsigned; lia) T) as Separate.
    rewrite add_zero in Separate; congruence.
  - pose proof (constructor_counters_distinct c d (W 1) t Different ltac:(rewrite one_unsigned; lia) T); congruence.
Qed.
Theorem protected_generation c m m' : ConstructorFrame c m m' ->
  readWord m' (tier0 1) (W 62)=readWord m (tier0 1) (W 62).
Proof.
  intro Frame; destruct (count_reserved _ (constructor_schema_wf c)) as [A [B Rest]].
  apply (frame_control _ _ _ _ _ Frame); congruence.
Qed.
Theorem protected_open c m m' : ConstructorFrame c m m' ->
  readWord m' (tier0 1) (W 1)=readWord m (tier0 1) (W 1).
Proof.
  intro Frame; destruct (count_reserved _ (constructor_schema_wf c)) as [_ [_ [A B]]].
  apply (frame_control _ _ _ _ _ Frame); congruence.
Qed.
Theorem protected_pool_top c m m' : ConstructorFrame c m m' ->
  readWord m' (tier0 1) (W 0)=readWord m (tier0 1) (W 0).
Proof.
  intro Frame; pose proof (count_bounds _ (constructor_schema_wf c)) as Bound.
  apply (frame_control _ _ _ _ _ Frame); intro Same; apply (f_equal U) in Same.
  - rewrite zero_unsigned in Same; lia.
  - rewrite zero_unsigned,count_address_value,one_unsigned in Same by (try apply constructor_schema_wf; rewrite one_unsigned; lia); lia.
Qed.
Theorem protected_constructor_field c d m m' t i f : c<>d -> ConstructorFrame c m m' ->
  field (constructorSchema d) m' t i f=field (constructorSchema d) m t i f.
Proof.
  intros Different Frame; unfold field,readWord; rewrite (proj1 (protected_constructor_arrays c d m m' t Different Frame)); reflexivity.
Qed.
Theorem protected_constructor_slot c d m m' t j : c<>d -> ConstructorFrame c m m' ->
  slotValue (constructorSchema d) m' t j=slotValue (constructorSchema d) m t j /\
  slotKey (constructorSchema d) m' t j=slotKey (constructorSchema d) m t j.
Proof.
  intros Different Frame; unfold slotValue,slotKey,slotAddress,slotStart,slotOffset,slotBase.
  rewrite (protected_generation c m m' Frame); unfold readWord;
    rewrite (proj2 (protected_constructor_arrays c d m m' t Different Frame)); split; reflexivity.
Qed.
Theorem protected_constructor_layout c d m m' t : c<>d -> ConstructorFrame c m m' ->
  TierLayout (constructorSchema d) m t -> TierLayout (constructorSchema d) m' t.
Proof.
  intros Different Frame Layout; unfold TierLayout,slotCount,slotOffset,readWord in *.
  rewrite (proj2 (protected_constructor_arrays c d m m' t Different Frame)); exact Layout.
Qed.
Print Assumptions protected_constructor_slot.
End AguaLArenaProtectedObservations.
