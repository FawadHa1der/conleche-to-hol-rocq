(** Exact indices of stack, array descriptors and ROM words in the emitted
    ABI initialization sequence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import AguaLTable AguaLAbiLayout AguaLAbiStores.
Import ListNotations AguaLTable AguaLAbiLayout AguaLAbiStores.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiValueIndices.
Lemma seq_at start count i : i<count -> nth_error (seq start count) i=Some (start+i).
Proof.
  revert start i; induction count as [|count IH]; intros start i Bound; [lia|].
  destruct i as [|i]; [cbn [seq nth_error]; f_equal; lia|].
  cbn [seq nth_error]; rewrite IH by lia; f_equal; lia.
Qed.
Lemma mapped_seq_at {A} (f:nat->A) count i : i<count -> nth_error (map f (seq 0 count)) i=Some (f i).
Proof. intro Bound; rewrite nth_error_map,seq_at by exact Bound; reflexivity. Qed.
Theorem abi_values_length t : List.length (abiVals t)=2+3*(nb t+nw t)+List.length (romVals (rom t)).
Proof. unfold abiVals; rewrite !length_app,!length_map,!length_seq; cbn [List.length]; lia. Qed.
Theorem abi_stack_high_at t : nth_error (abiVals t) 0=Some (SetupAddr (abiSlot+abiStack)).
Proof. reflexivity. Qed.
Theorem abi_stack_low_at t : nth_error (abiVals t) 1=Some (SetupAddr abiSlot).
Proof. reflexivity. Qed.
Theorem abi_base_at t p : p<nb t+nw t -> nth_error (abiVals t) (2+p)=Some (abiBase t p).
Proof.
  intro Bound; change (nth_error (map (abiBase t) (seq 0 (nb t+nw t))++map (abiLen t) (seq 0 (nb t+nw t))++map (abiLen32 t) (seq 0 (nb t+nw t))++romVals (rom t)) p=Some (abiBase t p)).
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem abi_length_at t p : p<nb t+nw t -> nth_error (abiVals t) (2+(nb t+nw t)+p)=Some (abiLen t p).
Proof.
  intro Bound; replace (2+(nb t+nw t)+p) with (2+((nb t+nw t)+p)) by lia.
  change (nth_error (map (abiBase t) (seq 0 (nb t+nw t))++map (abiLen t) (seq 0 (nb t+nw t))++map (abiLen32 t) (seq 0 (nb t+nw t))++romVals (rom t)) (nb t+nw t+p)=Some (abiLen t p)).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (nb t+nw t+p-(nb t+nw t)) with p by lia.
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem abi_halves_at t p : p<nb t+nw t -> nth_error (abiVals t) (2+2*(nb t+nw t)+p)=Some (abiLen32 t p).
Proof.
  intro Bound; replace (2+2*(nb t+nw t)+p) with (2+(2*(nb t+nw t)+p)) by lia.
  change (nth_error (map (abiBase t) (seq 0 (nb t+nw t))++map (abiLen t) (seq 0 (nb t+nw t))++map (abiLen32 t) (seq 0 (nb t+nw t))++romVals (rom t)) (2*(nb t+nw t)+p)=Some (abiLen32 t p)).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (2*(nb t+nw t)+p-(nb t+nw t)) with (nb t+nw t+p) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (nb t+nw t+p-(nb t+nw t)) with p by lia.
  rewrite nth_error_app1 by (rewrite length_map,length_seq; exact Bound).
  apply mapped_seq_at,Bound.
Qed.
Theorem abi_rom_at t i : nth_error (abiVals t) (2+3*(nb t+nw t)+i)=nth_error (romVals (rom t)) i.
Proof.
  replace (2+3*(nb t+nw t)+i) with (2+(3*(nb t+nw t)+i)) by lia.
  change (nth_error (map (abiBase t) (seq 0 (nb t+nw t))++map (abiLen t) (seq 0 (nb t+nw t))++map (abiLen32 t) (seq 0 (nb t+nw t))++romVals (rom t)) (3*(nb t+nw t)+i)=nth_error (romVals (rom t)) i).
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (3*(nb t+nw t)+i-(nb t+nw t)) with (2*(nb t+nw t)+i) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; replace (2*(nb t+nw t)+i-(nb t+nw t)) with (nb t+nw t+i) by lia.
  rewrite nth_error_app2 by (rewrite length_map,length_seq; lia).
  rewrite length_map,length_seq; f_equal; lia.
Qed.
Print Assumptions abi_rom_at.
End AguaLAbiValueIndices.
