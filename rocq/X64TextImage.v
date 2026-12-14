(** Select exactly the loaded text bytes. An interval apart from
    the ABI footprints suffices. Nothing outside the interval needs
    to be unmapped, and the image need not be followed by padding. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64CodeOverlay
  X64AbiOverlay AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64CodeOverlay
  X64AbiOverlay AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64TextImage.

Definition textImage (start : Z) (bytes : list byte) : memory :=
  fun p => if U p <? start then None else nth_error bytes (Z.to_nat (U p - start)).

Lemma image_cell start bytes p v : textImage start bytes p = Some v ->
  exists i, nth_error bytes i = Some v /\ U p = start + Z.of_nat i.
Proof.
  unfold textImage. destruct (U p <? start) eqn:Before; [discriminate|].
  intro Byte. apply Z.ltb_ge in Before.
  exists (Z.to_nat (U p - start)). split; [exact Byte|].
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma text_loaded start bytes m :
  BytesAt m (W start) bytes -> LoadedImage (textImage start bytes) m.
Proof.
  intros Loaded p v Cell. destruct (image_cell _ _ _ _ Cell) as [i [At Address]].
  specialize (Loaded i v At). unfold offset in Loaded.
  rewrite U_W, W_add_mod, <- Address, W_U in Loaded. exact Loaded.
Qed.

Lemma text_complete start bytes :
  0 <= start -> start + Z.of_nat (List.length bytes) < wordModulus ->
  BytesAt (textImage start bytes) (W start) bytes.
Proof.
  intros Lo Hi i v At.
  assert (Bound : (i < List.length bytes)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  unfold textImage, offset. rewrite (U_W start), W_add_mod, U_W, Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_ge (start + Z.of_nat i) start) ltac:(lia)).
  replace (start + Z.of_nat i - start) with (Z.of_nat i) by lia.
  now rewrite Nat2Z.id.
Qed.

Definition TextApart start count base size ip ni pp np sp :=
  forall x, AbiAddress base size ip ni pp np sp x ->
    U (address x) < start \/ start + Z.of_nat count <= U (address x).

Lemma text_apart start bytes base size ip ni pp np sp :
  TextApart start (List.length bytes) base size ip ni pp np sp ->
  AbiImageApart (textImage start bytes) base size ip ni pp np sp.
Proof.
  intros Apart x Place. specialize (Apart x Place).
  destruct (textImage start bytes (address x)) as [v|] eqn:Read; [|reflexivity].
  destruct (image_cell _ _ _ _ Read) as [i [At Where]].
  assert (Bound : (i < List.length bytes)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  lia.
Qed.

Lemma text_retained start bytes m :
  0 <= start -> start + Z.of_nat (List.length bytes) < wordModulus ->
  LoadedImage (textImage start bytes) m -> BytesAt m (W start) bytes.
Proof.
  intros Low High Loaded i v At. apply Loaded. exact (text_complete start bytes Low High i v At).
Qed.

End X64TextImage.
Print Assumptions X64TextImage.text_loaded.
Print Assumptions X64TextImage.text_complete.
Print Assumptions X64TextImage.text_apart.
