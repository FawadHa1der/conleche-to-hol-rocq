(** Physical write footprints inside one descriptor-position array. The
    shared separation rules cover byte/word/packed writes and bounded copies. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLProtectedMemory.
Import X64Words X64 X64Memory X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLProtectedMemory.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalArrayRegions.
Definition ArrayAddresses G p (A : word -> Prop) := forall q,A q -> InArray G p (Z.to_nat (U q)).
Lemma array_coordinate_bound G p x : LayoutOk G -> p<nb (layoutTable G)+nw (layoutTable G) -> InArray G p x ->
  (Z.of_nat x<wordModulus)%Z.
Proof. intros L P [_ X]; pose proof (layout_array_end L P); lia. Qed.
Theorem array_slice_addresses G p first count : LayoutOk G -> p<nb (layoutTable G)+nw (layoutTable G) ->
  first+count<=width (layoutTable G) p*arraySize G p ->
  ArrayAddresses G p (region (address (arrayAddress G p+first)) count).
Proof.
  intros L P Fit q [i [I Eq]]; subst q; rewrite coordinate_offset.
  - unfold InArray; lia.
  - eapply array_coordinate_bound; [exact L|exact P|unfold InArray; lia].
Qed.
Lemma array_addresses_table_safe G p A x : LayoutOk G -> p<nb (layoutTable G)+nw (layoutTable G) ->
  ArrayAddresses G p A -> InTable G x -> ~A (address x).
Proof.
  intros L P Arr Tab Aq; specialize (Arr _ Aq); rewrite bounded_coordinate in Arr by (eapply table_address_bound; eauto).
  apply (@layout_table_array G L x Tab); exists p; auto.
Qed.
Lemma array_addresses_stack_safe G p A x : LayoutOk G -> p<nb (layoutTable G)+nw (layoutTable G) ->
  ArrayAddresses G p A -> InStack G x -> ~A (address x).
Proof.
  intros L P Arr Stack Aq; specialize (Arr _ Aq); rewrite bounded_coordinate in Arr.
  - apply (@layout_stack_array G L x Stack); exists p; auto.
  - pose proof (layout_stack_end L); unfold InStack in Stack; lia.
Qed.
Lemma array_addresses_other_safe G p q A x : LayoutOk G -> p<nb (layoutTable G)+nw (layoutTable G) ->
  q<nb (layoutTable G)+nw (layoutTable G) -> p<>q -> ArrayAddresses G p A -> InArray G q x -> ~A (address x).
Proof.
  intros L P Q Other Arr Cell Aq; specialize (Arr _ Aq); rewrite bounded_coordinate in Arr by (eapply array_coordinate_bound; eauto).
  exact (@layout_array_disjoint G L p P q Q Other x Arr Cell).
Qed.
Lemma array_addresses_writable G p A top q : p<nb (layoutTable G)+nw (layoutTable G) -> ArrayAddresses G p A ->
  A q -> WritableAddress G top q.
Proof. intros P Arr Q; unfold WritableAddress,Writable; right; left; exists p; split; [exact P|apply Arr,Q]. Qed.
Lemma byte_write_addresses G p i : LayoutOk G -> p<nb (layoutTable G) -> i<arraySize G p ->
  ArrayAddresses G p (region (address (arrayAddress G p+i)) 1).
Proof. intros L P I; apply array_slice_addresses; [exact L|lia|rewrite byte_width by exact P; lia]. Qed.
Lemma word_write_addresses G p i : LayoutOk G -> nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  i<arraySize G p -> ArrayAddresses G p (region (address (arrayAddress G p+8*i)) 8).
Proof. intros L P B I; apply array_slice_addresses; [exact L|exact B|rewrite word_width by exact P; lia]. Qed.
Lemma packed_write_addresses G p i : LayoutOk G -> nb (layoutTable G)<=p -> p<nb (layoutTable G)+nw (layoutTable G) ->
  i<2*arraySize G p -> ArrayAddresses G p (region (address (arrayAddress G p+4*i)) 4).
Proof. intros L P B I; apply array_slice_addresses; [exact L|exact B|rewrite word_width by exact P; lia]. Qed.
Print Assumptions array_slice_addresses.
Print Assumptions array_addresses_other_safe.
End AguaLPhysicalArrayRegions.
