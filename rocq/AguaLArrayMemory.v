(** Source finite arrays represented by actual byte memory. These lemmas
    derive all expression read widths from one byte/word array relation;
    packed-field correspondence is proved rather than assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64MemoryPacked
  AguaL AguaLCompilerLoad AguaLCompilerRead.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames X64MemoryPacked
  AguaLCompilerLoad AguaLCompilerRead.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLArrayMemory.
Definition BytesAt (m : memory) (xs : list byte) bp := forall j b,nth_error xs j=Some b -> m (offset bp j)=Some b.
Definition WordsAt m (xs : list word) bp := forall j w,nth_error xs j=Some w ->
  load 8 m (offset bp (8*j))=Some (U w).
Lemma getZ_index A (xs : list A) i v : AguaL.getZ xs i=Some v -> nth_error xs (Z.to_nat i)=Some v.
Proof.
  intro H; pose proof (@getZ_bound A xs i v H) as B.
  rewrite <-AguaL.getZ_nat,Z2Nat.id by lia; exact H.
Qed.
Lemma offset_word_index bp i : 0<=i -> offset bp (8*Z.to_nat i)=W (U bp+8*i).
Proof. intro I; unfold offset; rewrite Nat2Z.inj_mul,Z2Nat.id by exact I; reflexivity. Qed.
Theorem word_array_read m xs bp i w : WordsAt m xs bp -> AguaL.getZ xs i=Some w ->
  load 8 m (W (U bp+8*i))=Some (U w).
Proof.
  intros A E; pose proof (@getZ_bound word xs i w E) as B.
  rewrite <-offset_word_index by lia; apply A; apply getZ_index,E.
Qed.
Theorem byte_array_read m xs bp i b : BytesAt m xs bp -> AguaL.getZ xs i=Some b ->
  load 1 m (W (U bp+i))=Some (UB b).
Proof.
  intros A E; pose proof (@getZ_bound byte xs i b E) as B.
  specialize (A _ _ (@getZ_index byte xs i b E)); unfold offset in A; rewrite Z2Nat.id in A by lia.
  cbn [load]; rewrite A; f_equal; ring.
Qed.
Lemma lower_half_range w : 0<=U w mod 4294967296<4294967296.
Proof. apply Z.mod_pos_bound; lia. Qed.
Lemma upper_half_range w : 0<=U w/4294967296<4294967296.
Proof.
  pose proof (U_range w) as R; split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|exact (proj2 R)].
Qed.
Lemma half32b_low w : AguaL.half32b false w=W (U w mod 4294967296).
Proof.
  unfold AguaL.half32b.
  change (W (Z.land (U w) (Z.ones 32))=W (U w mod 4294967296)).
  rewrite Z.land_ones by lia; reflexivity.
Qed.
Lemma half32b_high w : AguaL.half32b true w=W (U w/4294967296).
Proof. unfold AguaL.half32b; rewrite Z.shiftr_div_pow2 by lia; reflexivity. Qed.
Lemma low_half_unsigned w : U (W (U w mod 4294967296))=U w mod 4294967296.
Proof. rewrite U_W,Z.mod_small; [reflexivity|pose proof (lower_half_range w); unfold wordModulus; lia]. Qed.
Lemma high_half_unsigned w : U (W (U w/4294967296))=U w/4294967296.
Proof. rewrite U_W,Z.mod_small; [reflexivity|pose proof (upper_half_range w); unfold wordModulus; lia]. Qed.
Lemma half_address bp i : offset (W (U bp+8*U i)) 4=readAddress (ReadHalf true) bp i.
Proof.
  unfold offset,readAddress,readScale,readDisp; cbn [scaleZ]. rewrite U_W,W_add_mod; reflexivity.
Qed.
Theorem word_half_read m xs bp i w high : WordsAt m xs bp -> AguaL.getZ xs (U i)=Some w ->
  load 4 m (readAddress (ReadHalf high) bp i)=Some (U (AguaL.half32b high w)).
Proof.
  intros A E; pose proof (@word_array_read m xs bp (U i) w A E) as L.
  destruct (@word_halves m (W (U bp+8*U i)) w L) as [Lo Hi].
  destruct high.
  - rewrite <-half_address,half32b_high,high_half_unsigned; exact Hi.
  - rewrite half32b_low,low_half_unsigned.
    change (load 4 m (W (U bp+8*U i+0))=Some (U w mod 4294967296)).
    rewrite Z.add_0_r; exact Lo.
Qed.
Theorem packed_word_read m xs bp i w : WordsAt m xs bp -> AguaL.getZ xs (U i/2)=Some w ->
  load 4 m (readAddress Read32 bp i)=Some (U (AguaL.half32 w i)).
Proof.
  intros A E; pose proof (@word_array_read m xs bp (U i/2) w A E) as L.
  destruct (@word_halves m (W (U bp+8*(U i/2))) w L) as [Lo Hi].
  pose proof (Z.div_mod (U i) 2 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (U i) 2 ltac:(lia)) as R.
  unfold AguaL.half32; destruct (U i mod 2 =? 0) eqn:Even.
  - apply Z.eqb_eq in Even; rewrite low_half_unsigned.
    unfold readAddress,readScale,readDisp; cbn [scaleZ].
    replace (U bp+4*U i+0) with (U bp+8*(U i/2)) by lia; exact Lo.
  - apply Z.eqb_neq in Even; assert (Odd : U i mod 2=1) by lia.
    rewrite high_half_unsigned. unfold offset in Hi; rewrite U_W,W_add_mod in Hi.
    unfold readAddress,readScale,readDisp; cbn [scaleZ].
    replace (U bp+4*U i+0) with (U bp+8*(U i/2)+4) by lia; exact Hi.
Qed.
Lemma load_prefix n xs m a : (n<=List.length xs)%nat -> BytesAt m xs a ->
  load n m a=Some (AguaL.leBytes (firstn n xs)).
Proof.
  revert xs a; induction n as [|n IH]; intros xs a Bound Bytes; [reflexivity|].
  destruct xs as [|b bs]; [cbn in Bound; lia|].
  assert (Head : m a=Some b) by (specialize (Bytes 0%nat b eq_refl); now rewrite offset_zero in Bytes).
  assert (Tail : BytesAt m bs (add a (W 1))).
  { intros j v E; rewrite offset_next; apply (Bytes (Datatypes.S j) v E). }
  assert (BoundTail : (n<=List.length bs)%nat) by (cbn [List.length] in Bound; lia).
  pose proof (IH bs (add a (W 1)) BoundTail Tail) as LoadedTail.
  cbn [load firstn AguaL.leBytes]. rewrite Head,LoadedTail; reflexivity.
Qed.
Lemma skipZ_nat A (xs : list A) n : AguaL.skipZ xs (Z.of_nat n)=skipn n xs.
Proof.
  revert xs; induction n as [|n IH]; intros [|x xs]; try reflexivity.
  cbn [AguaL.skipZ skipn]. rewrite Nat2Z.inj_succ.
  replace (0 <? Z.succ (Z.of_nat n)) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.succ (Z.of_nat n)-1) with (Z.of_nat n) by lia; apply IH.
Qed.
Lemma bytes_skip m xs bp n : BytesAt m xs bp -> BytesAt m (skipn n xs) (offset bp n).
Proof. intros A j b E; rewrite offset_add; apply A; now rewrite <-nth_error_skipn. Qed.
Theorem byte_block_read m xs bp i : BytesAt m xs bp -> U i+8<=Z.of_nat (List.length xs) ->
  load 8 m (W (U bp+U i))=Some (AguaL.leBytes (firstn 8 (AguaL.skipZ xs (U i)))).
Proof.
  intros A B; pose proof (U_range i) as I.
  replace (U i) with (Z.of_nat (Z.to_nat (U i))) by (rewrite Z2Nat.id by lia; reflexivity).
  rewrite skipZ_nat; change (load 8 m (offset bp (Z.to_nat (U i)))=
    Some (AguaL.leBytes (firstn 8 (skipn (Z.to_nat (U i)) xs)))).
  apply load_prefix; [rewrite List.length_skipn; rewrite <-Z2Nat.id in B by lia; lia|apply bytes_skip,A].
Qed.
Print Assumptions packed_word_read.
Print Assumptions byte_block_read.
End AguaLArrayMemory.
