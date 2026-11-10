(** Zero-filled ABI word arrays keep their contents across table setup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiArraySlots AguaLAbiStores AguaLAbiValueBounds
  AguaLAbiDescriptorMemory AguaLAbiMemoryFrame.
Import ListNotations X64Words X64 X64Memory AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiArraySlots AguaLAbiStores AguaLAbiValueBounds
  AguaLAbiDescriptorMemory AguaLAbiMemoryFrame.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiZeroWords.
Lemma zero_byte j : byteAt j 0=B 0.
Proof. induction j; [reflexivity|change (byteAt j 0=B 0); exact IHj]. Qed.
Lemma load_zero_bytes m x : (forall j,j<8 -> m (address (x+j))=Some (B 0)) -> load 8 m (address x)=Some 0%Z.
Proof.
  intro Zero; change (load 8 m (address x)=Some (0 mod bytesModulus 8)%Z); apply load_cells.
  intros j J; rewrite address_offset,zero_byte; apply Zero,J.
Qed.
Lemma repeat_at {A} (v x:A) n i : nth_error (repeat x n) i=Some v -> i<n /\ v=x.
Proof.
  revert i; induction n as [|n IH]; intros [|i] At; try discriminate.
  - cbn [repeat nth_error] in At; injection At as E; subst v; split; [lia|reflexivity].
  - cbn [repeat nth_error] in At; specialize (IH i At); intuition lia.
Qed.
Theorem initialized_word_zero t registers base size input n pins np m p i : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> registers R8=address base -> ZeroRegion m base size ->
  2<=p -> p<nb t+nw t -> i<arraySize (abiLayout t base input n pins np) p ->
  load 8 (initializedMemory registers t m) (address (arrayAddress (abiLayout t base input n pins np) p+8*i))=Some 0%Z.
Proof.
  intros Check Geometry Base Zero Lower Upper Index; apply load_zero_bytes; intros j J.
  assert (Location:InWordArray (abiLayout t base input n pins np) p
    (arrayAddress (abiLayout t base input n pins np) p+8*i+j)) by (unfold InWordArray; lia).
  pose proof (@abi_word_region t base input n pins np p _ Check Lower Upper Location) as Region.
  pose proof (@abi_values_table_bound t Check) as Table; pose proof (@abi_geom_need t base size input n pins np Geometry) as Need.
  eapply initialized_zero_after; eauto; lia.
Qed.
Print Assumptions initialized_word_zero.
End AguaLAbiZeroWords.
