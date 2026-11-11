(** Exact physical observations of every other constructor survive append.
    Semantic cross-constructor node interpretation is a separate arena invariant. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaRelation AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads
  AguaLArenaAppendControl AguaLArenaConstructorSeparation.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaRelation AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads
  AguaLArenaAppendControl AguaLArenaConstructorSeparation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstructorAppendFrame.
Local Opaque U W add mul eqb.
Theorem append_other_constructor_arrays c d m t u vs j i q : c<>d ->
  words (appendRecord (constructorSchema c) m t vs j i q) (tierA (recordArray (constructorSchema d)) u)=
    words m (tierA (recordArray (constructorSchema d)) u) /\
  words (appendRecord (constructorSchema c) m t vs j i q) (tierA (slotArray (constructorSchema d)) u)=
    words m (tierA (slotArray (constructorSchema d)) u).
Proof.
  intro Different; destruct (constructor_arrays_distinct c d Different) as [RR [RS [SR SS]]].
  split; apply append_array_frame.
  - apply tier_array_distinct; congruence.
  - apply tier_array_distinct; congruence.
  - apply schema_records_control,constructor_schema_wf.
  - apply tier_array_distinct; congruence.
  - apply tier_array_distinct; congruence.
  - apply schema_slots_control,constructor_schema_wf.
Qed.
Theorem append_other_constructor_count c d m t u vs j i q : c<>d -> U t<2 -> U u<2 ->
  count (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u=
    count (constructorSchema d) m u.
Proof.
  intros Different T V; unfold count; rewrite append_control by (try assumption; apply constructor_schema_wf).
  rewrite (proj2 (eqb_false _ _) (constructor_counters_distinct c d t u Different T V)); reflexivity.
Qed.
Theorem append_other_constructor_field c d m t u vs j i q node f : c<>d ->
  field (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u node f=
    field (constructorSchema d) m u node f.
Proof.
  intro Different; unfold field,readWord; rewrite (proj1 (append_other_constructor_arrays c d m t u vs j i q Different)); reflexivity.
Qed.
Theorem append_other_constructor_slot c d m t u vs j i q slot : c<>d -> U t<2 ->
  slotValue (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u slot=
    slotValue (constructorSchema d) m u slot /\
  slotKey (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u slot=
    slotKey (constructorSchema d) m u slot.
Proof.
  intros Different T; unfold slotValue,slotKey; rewrite append_base by (try assumption; apply constructor_schema_wf).
  unfold slotAddress,slotStart,slotOffset,readWord.
  rewrite (proj2 (append_other_constructor_arrays c d m t u vs j i q Different)); split; reflexivity.
Qed.
Theorem append_other_constructor_layout c d m t u vs j i q : c<>d ->
  TierLayout (constructorSchema d) m u ->
  TierLayout (constructorSchema d) (appendRecord (constructorSchema c) m t vs j i q) u.
Proof.
  intros Different Layout; unfold TierLayout,slotCount,slotOffset,readWord in *.
  rewrite (proj2 (append_other_constructor_arrays c d m t u vs j i q Different)); exact Layout.
Qed.
Print Assumptions append_other_constructor_slot.
End AguaLArenaConstructorAppendFrame.
