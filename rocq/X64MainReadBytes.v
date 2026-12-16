(** Track the actual bytes at the dynamically advanced read destination.
    The allocation lies below the CALL slot, so subsequent CALL writes
    cannot disturb any byte in the prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64MainReadRequest AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  X64MainReadRequest AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadBytes.

Definition amount (xs : list byte) := Z.of_nat (List.length xs).
Definition used xs := W (amount xs).
Definition Below sp ptr cap := U ptr + U cap <= Z.of_nat sp.
Definition PrefixFrame ptr (xs : list byte) (before after : memory) :=
  forall i, (i < List.length xs)%nat -> after (offset ptr i) = before (offset ptr i).
Definition PrefixRead f b sp jobs desc cap ptr xs sent :=
  ReadRequest f b sp jobs desc cap (used xs) ptr sent /\ BytesAt (dmem sent) ptr xs.

Local Opaque W U store load.

Lemma amount_nonneg xs : 0 <= amount xs.
Proof. unfold amount. lia. Qed.

Lemma amount_app xs ys : amount (xs ++ ys) = amount xs + amount ys.
Proof. unfold amount. rewrite app_length, Nat2Z.inj_add. reflexivity. Qed.

Lemma used_exact xs : amount xs < wordModulus -> U (used xs) = amount xs.
Proof. intro Fit. unfold used. rewrite U_W. apply Z.mod_small. exact (conj (amount_nonneg xs) Fit). Qed.

Lemma used_add xs ys : add (used ys) (used xs) = used (xs ++ ys).
Proof. unfold used. rewrite AguaLGenLea.W_add_W, amount_app, Z.add_comm. reflexivity. Qed.

Lemma dest ptr xs : add ptr (used xs) = offset ptr (List.length xs).
Proof.
  change (add ptr (W (amount xs)) = W (U ptr + amount xs)).
  rewrite <- (AguaLGenLea.W_add_W (U ptr) (amount xs)), W_U. reflexivity.
Qed.

Lemma join m ptr xs ys :
  BytesAt m ptr xs -> BytesAt m (offset ptr (List.length xs)) ys ->
  BytesAt m ptr (xs ++ ys).
Proof.
  intros First Last i x Cell. destruct (Nat.lt_ge_cases i (List.length xs)) as [Earlier|Later].
  - rewrite nth_error_app1 in Cell by exact Earlier. exact (First i x Cell).
  - rewrite nth_error_app2 in Cell by exact Later.
    specialize (Last _ _ Cell). rewrite offset_add in Last.
    replace (List.length xs+(i-List.length xs))%nat with i in Last by lia. exact Last.
Qed.

Lemma frame_bytes ptr xs m m' :
  BytesAt m ptr xs -> PrefixFrame ptr xs m m' -> BytesAt m' ptr xs.
Proof.
  intros First Same i x Cell.
  assert (Bound : (i < List.length xs)%nat) by (apply nth_error_Some; rewrite Cell; discriminate).
  rewrite (Same i Bound). exact (First i x Cell).
Qed.

Lemma at_reply f b sp jobs desc cap ptr xs sent stop ys :
  PrefixRead f b sp jobs desc cap ptr xs sent ->
  PrefixFrame ptr xs (dmem sent) (dmem stop) ->
  BytesAt (dmem stop) (regs sent RSI) ys -> BytesAt (dmem stop) ptr (xs ++ ys).
Proof.
  intros [(_ & Where & _) Old] Same New. rewrite Where, dest in New.
  exact (join _ _ _ _ (frame_bytes _ _ _ _ Old Same) New).
Qed.

Lemma store_bytes sp ptr cap xs m v :
  Z.of_nat (sp+8) < wordModulus -> Below sp ptr cap -> amount xs <= U cap ->
  BytesAt m ptr xs -> BytesAt (store 8 m (address sp) (U v)) ptr xs.
Proof.
  intros Top Space Fit Read. apply (frame_bytes _ _ _ _ Read).
  intros i I. apply store_word_frame. intros j J. rewrite address_offset.
  intro Same. apply (f_equal U) in Same.
  unfold Below in Space. unfold amount in Fit. pose proof (U_range ptr).
  unfold offset in Same. rewrite U_W, Z.mod_small, address_value in Same by lia. lia.
Qed.

Lemma request_bounds f b sp jobs desc cap ptr xs sent :
  PrefixRead f b sp jobs desc cap ptr xs sent -> amount xs < U cap ->
  regs sent RSI = offset ptr (List.length xs) /\
  U (regs sent RDX) = U cap - amount xs.
Proof.
  intros [(_ & Ptr & Room & _) _] Fit.
  split; [rewrite Ptr; apply dest|].
  pose proof (U_range cap). pose proof (amount_nonneg xs).
  rewrite Room, sub_unsigned, used_exact, Z.mod_small by lia. reflexivity.
Qed.

Lemma positive_count ys :
  (0 < List.length ys)%nat -> amount ys < halfModulus ->
  0 <= X64Words.S (used ys) /\ used ys <> W 0.
Proof.
  intros Nonempty Small.
  assert (Pos : 0 < amount ys) by (unfold amount; lia).
  assert (Exact : U (used ys) = amount ys) by
    (apply used_exact; unfold halfModulus, wordModulus in *; lia).
  split.
  - unfold X64Words.S. rewrite Exact, (proj2 (Z.ltb_lt _ _) Small). lia.
  - intro Bad. apply (f_equal U) in Bad. rewrite Exact, U_W in Bad.
    change (amount ys = 0) in Bad. lia.
Qed.

End X64MainReadBytes.
Print Assumptions X64MainReadBytes.at_reply X64MainReadBytes.store_bytes
  X64MainReadBytes.request_bounds X64MainReadBytes.positive_count.
