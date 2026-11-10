(** Arithmetic facts for the actual ABI slot partition and its checked
    minimum lengths. No layout/execution correspondence is postulated. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLTable AguaLAbiLayout.
Import ListNotations X64Words AguaLTable AguaLAbiLayout.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiGeometry.
Definition InSlot base j x := base+abiSlot*j<=x<base+abiSlot*j+abiSlot.
Theorem abi_slot_positive : 0<abiSlot.
Proof. pose proof abi_slot_value; lia. Qed.
Theorem slot_unique base j k x : InSlot base j x -> InSlot base k x -> j=k.
Proof. unfold InSlot; pose proof abi_slot_positive; nia. Qed.
Theorem slot_below base j x n : InSlot base j x -> j<n -> x<base+abiSlot*n.
Proof. unfold InSlot; pose proof abi_slot_positive; nia. Qed.
Theorem slot_above base j x n : InSlot base j x -> n<=j -> base+abiSlot*n<=x.
Proof. unfold InSlot; pose proof abi_slot_positive; nia. Qed.
Theorem slot_index t p : nb t=2 -> slotOf t p=p.
Proof. intro NB; unfold slotOf,nbuf; rewrite NB; cbn [Nat.min]; lia. Qed.
Theorem abi_table_checked t : abiTabOk t=true -> nb t=2 /\ tableSaveEnd t<=2^31 /\ abiNeed t<2^64 /\ abiTblOk t=true.
Proof.
  unfold abiTabOk; rewrite !andb_true_iff; intros [[[[NB Table] Need] Mins] Relative].
  apply Nat.eqb_eq in NB; apply Nat.leb_le in Table; apply Nat.ltb_lt in Need; auto.
Qed.
Lemma minimum_lookup_bound key xs cap : 0<cap -> forallb (fun x=>Nat.ltb (snd x) cap) xs=true ->
  lookupMinimum key xs<cap.
Proof.
  induction xs as [|[k value] xs IH]; intros Pos All; [exact Pos|].
  cbn [forallb snd] in All; apply andb_true_iff in All as [Head Tail].
  cbn [lookupMinimum]; destruct (BinNat.N.eqb key k); [apply Nat.ltb_lt,Head|apply IH; assumption].
Qed.
Theorem abi_minimum_bound t a : abiTabOk t=true -> min64 t a<2^31.
Proof.
  unfold abiTabOk; rewrite !andb_true_iff; intros [[[[NB Table] Need] Mins] Relative].
  unfold min64; apply minimum_lookup_bound; [pose proof (Nat.pow_nonzero 2 31 ltac:(lia)); lia|exact Mins].
Qed.
Theorem abi_minimum_words t a : abiTabOk t=true -> min64 t a<=abiWords.
Proof.
  intro Check; pose proof (@abi_minimum_bound t a Check) as Bound.
  assert (2^31<=2^32) by (apply Nat.pow_le_mono_r; lia).
  unfold abiWords; lia.
Qed.
Theorem abi_size_bound t a : abiTabOk t=true -> abiSz t a<=abiWords.
Proof. intro Check; unfold abiSz; destruct (tbl64 t a); [apply abi_minimum_words,Check|reflexivity]. Qed.
Theorem abi_size_minimum t a : abiTabOk t=true -> min64 t a<=abiSz t a.
Proof. intro Check; unfold abiSz; destruct (tbl64 t a); [reflexivity|apply abi_minimum_words,Check]. Qed.
Print Assumptions slot_unique.
Print Assumptions abi_size_minimum.
End AguaLAbiGeometry.
