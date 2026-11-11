(** Full empty two-tier store relation for the actual presized zero loader.
    Capacities come from cap_check; no logical representation premise is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLPresizeTables AguaLPresizeFrame AguaLPresizeEmpty AguaLPresizeLoaded AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaEmptySlots.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLPresizeTables AguaLPresizeFrame AguaLPresizeLoaded AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaEmptySlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaInitialStore.
Lemma checked_cons_bounds slots m a : CapacitiesN slots m -> In (CapacitySlot a true) slots ->
  18<=Z.of_nat (List.length (words m a)) /\ Z.of_nat (List.length (words m a))<2305843009213693952.
Proof.
  intros [Slots Tail] Member; apply Forall_forall with (x:=CapacitySlot a true) in Slots; [|exact Member].
  exact (proj2 Slots eq_refl).
Qed.
Lemma high_tier_outside a app lam all : ~In (Tiered a true) [tier0 app;tier0 lam;tier0 all].
Proof. intros [Eq|[Eq|[Eq|No]]]; try discriminate; contradiction. Qed.
Lemma control_outside app lam all : app<>1%nat -> lam<>1%nat -> all<>1%nat ->
  ~In (tier0 1) [tier0 app;tier0 lam;tier0 all].
Proof. intros App Lam All [Eq|[Eq|[Eq|No]]]; try contradiction; inversion Eq; subst; contradiction. Qed.
Lemma presized_read_untouched input pins size mode value byteArray app lam all a i :
  ~In a [tier0 app;tier0 lam;tier0 all] ->
  readWord (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray app lam all) a i=W 0.
Proof.
  intro Outside; unfold readWord.
  rewrite (@header_other [tier0 app;tier0 lam;tier0 all] _ _
    (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray app lam all) a Outside).
  apply load_heap_zero.
Qed.
Theorem presized_store_empty A D k s eq R hash keyPredicate slots input pins size mode value byteArray app lam all :
  In (CapacitySlot (tier0 (slotArray s)) true) slots ->
  In (CapacitySlot (Tiered (slotArray s) true) true) slots ->
  U (countAddress s)+2<=256 -> app<>1%nat -> lam<>1%nat -> all<>1%nat ->
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  StoreRelation A D k s eq R hash keyPredicate
    (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray app lam all)
    false (empty A (handle k) D) (empty A (handle k) D).
Proof.
  intros Low High Count App Lam All Caps.
  set (m:=setGlobal (loadHeap input pins size) mode value).
  set (out:=presizeTablesMem m byteArray app lam all).
  assert (Frame:HeaderFrame [tier0 app;tier0 lam;tier0 all] m out) by apply presize_tables_header_frame.
  assert (Zero:forall i,readWord out (tier0 1) i=W 0).
  { intro i; apply presized_read_untouched,control_outside; assumption. }
  assert (HighZero:forall i,readWord out (tierA (slotArray s) (W 1)) i=W 0).
  { intro i; rewrite capacity_tier_one; apply presized_read_untouched,high_tier_outside. }
  assert (LowEmpty:AguaLPresizeEmpty.EmptyConsMemory out (slotArray s)).
  { apply loaded_capacity_presized_empty with (slots:=slots); assumption. }
  destruct (checked_cons_bounds slots m (tier0 (slotArray s)) Caps Low) as [LowMin LowMax].
  destruct (checked_cons_bounds slots m (Tiered (slotArray s) true) Caps High) as [HighMin HighMax].
  apply store_relation_empty; [|exact Zero| |].
  - rewrite (header_sizes Frame); destruct Caps as [_ [Ctl _]].
    change (256<=Z.of_nat (List.length (words m (tier0 1)))) in Ctl.
    lia.
  - split.
    + apply empty_cons_tier_layout; [exact LowEmpty|rewrite (header_sizes Frame); exact LowMax].
    + apply zero_tier_layout; [exact HighZero|rewrite (header_sizes Frame),capacity_tier_one; exact HighMin|
        rewrite (header_sizes Frame),capacity_tier_one; exact HighMax].
  - intros t j Tier Inside; destruct Tier as [Tier|Tier]; subst t.
    + apply empty_cons_slot_value; [exact LowEmpty|rewrite (header_sizes Frame); exact LowMax|exact Inside].
    + apply zero_tier_slots,HighZero.
Qed.
Print Assumptions presized_store_empty.
End AguaLArenaInitialStore.
