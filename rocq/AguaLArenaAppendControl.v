(** The appended node count changes; generation and scratch-open controls survive. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaAppend AguaLArenaAppendReads.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendControl.
Local Opaque U W add mul.
Theorem append_count s m t vs j c q : SchemaWF s -> U t<2 ->
  bound (add (countAddress s) t) (words m (tier0 1))=true ->
  count s (appendRecord s m t vs j c q) t=add c (W 1).
Proof.
  intros WF T Inside; unfold count; rewrite append_control by assumption.
  rewrite X64Words.eqb_refl,Inside; reflexivity.
Qed.
Lemma count_not_reserved s t : SchemaWF s -> U t<2 ->
  add (countAddress s) t<>W 62 /\ add (countAddress s) t<>W 1.
Proof.
  intros WF T; destruct (count_reserved s WF) as [A [B [C D]]].
  destruct (tier_small_cases t T) as [-> | ->]; [rewrite add_zero|]; tauto.
Qed.
Theorem append_generation s m t vs j c q : SchemaWF s -> U t<2 ->
  readWord (appendRecord s m t vs j c q) (tier0 1) (W 62)=readWord m (tier0 1) (W 62).
Proof.
  intros WF T; rewrite append_control by assumption.
  rewrite (proj2 (eqb_false _ _) (proj1 (count_not_reserved s t WF T))); reflexivity.
Qed.
Theorem append_open s m t vs j c q : SchemaWF s -> U t<2 ->
  readWord (appendRecord s m t vs j c q) (tier0 1) (W 1)=readWord m (tier0 1) (W 1).
Proof.
  intros WF T; rewrite append_control by assumption.
  rewrite (proj2 (eqb_false _ _) (proj2 (count_not_reserved s t WF T))); reflexivity.
Qed.
Theorem append_base s m t u vs j c q : SchemaWF s -> U t<2 ->
  slotBase (appendRecord s m t vs j c q) u=slotBase m u.
Proof. intros WF T; unfold slotBase; rewrite append_generation by assumption; reflexivity. Qed.
Print Assumptions append_base.
End AguaLArenaAppendControl.
