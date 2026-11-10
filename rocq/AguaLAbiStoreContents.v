(** Contents of the concrete consecutive ABI writes, including byte framing.
    Bounds prohibit a full-address-space overlap but permit wrapped pointers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory AguaLAbiStores AguaLAbiStoreMemory.
Import ListNotations X64Words X64 X64Memory AguaLAbiStores AguaLAbiStoreMemory.
Set Implicit Arguments.
Module AguaLAbiStoreContents.
Lemma setup_cell_offset registers off i : offset (setupCell registers off) i=setupCell registers (off+i).
Proof. unfold offset,setupCell; rewrite U_W,W_add_mod,Nat2Z.inj_add; f_equal; lia. Qed.
Theorem setup_memory_outside registers off values m q :
  (forall j,(j<8*List.length values)%nat -> q<>offset (setupCell registers off) j) ->
  setupMemory registers off values m q=m q.
Proof.
  revert off m; induction values as [|v values IH]; intros off m Outside; [reflexivity|].
  cbn [setupMemory]; rewrite IH.
  - apply store_outside; intros j Bound; apply Outside; cbn [List.length]; lia.
  - intros j Bound; rewrite setup_cell_offset.
    replace (off+8+j)%nat with (off+(8+j))%nat by lia.
    rewrite <- (setup_cell_offset registers off (8+j)); apply Outside; cbn [List.length]; lia.
Qed.
Theorem setup_memory_byte registers off values m i v j :
  nth_error values i=Some v -> (j<8)%nat ->
  (Z.of_nat (8*List.length values)<=wordModulus)%Z ->
  setupMemory registers off values m (offset (setupCell registers off) (8*i+j))=
    Some (byteAt j (U (setupValueOf registers v))).
Proof.
  revert off m i v; induction values as [|head values IH]; intros off m i v At J Bound;
    [destruct i; discriminate|].
  cbn [setupMemory]; destruct i as [|i].
  - cbn [nth_error] in At; inversion At; subst v; cbn [Nat.mul Nat.add].
    rewrite setup_memory_outside.
    + apply store_at; [exact J|unfold wordModulus; lia].
    + intros k K; rewrite (setup_cell_offset registers (off+8) k).
      replace (off+8+k)%nat with (off+(8+k))%nat by lia.
      rewrite <- (setup_cell_offset registers off (8+k)).
      intro Same; apply offset_injective in Same; cbn [List.length] in Bound; lia.
  - cbn [nth_error] in At.
    replace (8*Datatypes.S i+j)%nat with (8+(8*i+j))%nat by lia.
    rewrite setup_cell_offset.
    replace (off+(8+(8*i+j)))%nat with (off+8+(8*i+j))%nat by lia.
    rewrite <- (setup_cell_offset registers (off+8) (8*i+j)).
    apply IH; [exact At|exact J|cbn [List.length] in Bound; lia].
Qed.
Theorem setup_memory_load registers off values m i v :
  nth_error values i=Some v -> (Z.of_nat (8*List.length values)<=wordModulus)%Z ->
  load 8 (setupMemory registers off values m) (setupCell registers (off+8*i))=
    Some (U (setupValueOf registers v)).
Proof.
  intros At Bound; rewrite <- (Z.mod_small (U (setupValueOf registers v)) wordModulus) by apply U_range.
  change (load 8 (setupMemory registers off values m) (setupCell registers (off+8*i))=
    Some (U (setupValueOf registers v) mod bytesModulus 8)%Z).
  apply load_cells; intros j J; rewrite setup_cell_offset.
  replace (off+8*i+j)%nat with (off+(8*i+j))%nat by lia.
  rewrite <- (setup_cell_offset registers off (8*i+j)).
  eapply setup_memory_byte; eauto.
Qed.
Print Assumptions setup_memory_load.
End AguaLAbiStoreContents.
