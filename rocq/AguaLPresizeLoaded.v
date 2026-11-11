(** Derive the presized empty-table invariant from the actual zero loader
    and the real capacity stage; no extra memory-layout certificate is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLConsPresize AguaLPresizeWords AguaLPresizeLayout AguaLPresizeTables AguaLPresizeEmpty.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLConsPresize AguaLPresizeWords AguaLPresizeLayout AguaLPresizeTables AguaLPresizeEmpty.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPresizeLoaded.
Lemma getD_repeat_zero n i : getD (W 0) (repeat (W 0) n) i=W 0.
Proof.
  revert i; induction n; intro i; [reflexivity|].
  cbn [repeat]; unfold getD; cbn [getZ]; destruct (Z.eqb i 0); [reflexivity|].
  destruct (0<?i); [apply IHn|reflexivity].
Qed.
Lemma load_heap_zero input pins size mode value a i :
  getD (W 0) (words (setGlobal (loadHeap input pins size) mode value) a) i=W 0.
Proof. apply getD_repeat_zero. Qed.
Lemma load_heap_empty input pins size mode value a :
  18<=Z.of_nat (size (tier0 a)) -> EmptyConsMemory (setGlobal (loadHeap input pins size) mode value) a.
Proof.
  intro Min; split; [|intros; apply load_heap_zero].
  unfold ConsHeaderLayout; rewrite count_zero_header by apply load_heap_zero.
  rewrite presize_eight_unsigned; change (8<=8 /\ 8 mod 8=0 /\
    2+2*8<=Z.of_nat (List.length (repeat (W 0) (size (tier0 a))))).
  rewrite repeat_length; repeat split; lia.
Qed.
Theorem loaded_capacity_presized_empty slots input pins size mode value inputArray app lam all a :
  In (CapacitySlot (tier0 a) true) slots ->
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  EmptyConsMemory (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) inputArray app lam all) a.
Proof.
  intros Member [Slots Tail]; apply Forall_forall with (x:=CapacitySlot (tier0 a) true) in Slots; [|exact Member].
  destruct Slots as [Bound Cons]; specialize (Cons eq_refl).
  cbn [capacityArray capacityCons words setGlobal loadHeap] in Bound,Cons.
  rewrite repeat_length in Bound,Cons.
  apply presize_tables_empty_preserved.
  - apply load_heap_empty; exact (proj1 Cons).
  - cbn [words setGlobal loadHeap]; rewrite repeat_length; unfold wordModulus; lia.
Qed.
Print Assumptions loaded_capacity_presized_empty.
End AguaLPresizeLoaded.
