(** Byte-memory facts used by the actual compiler's representation relation.
    Addresses wrap at 64 bits, including accesses crossing address zero. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64.
Import X64Words X64.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64Memory.
Definition offset (a : word) (i : nat) := W (U a + Z.of_nat i).
Lemma offset_zero a : offset a 0 = a.
Proof. unfold offset; rewrite Z.add_0_r; apply W_U. Qed.
Lemma offset_next a i : offset (add a (W 1)) i = offset a (Datatypes.S i).
Proof.
  unfold offset,add. rewrite U_W. change (W ((U a+1) mod wordModulus + Z.of_nat i) =
    W (U a + Z.of_nat (Datatypes.S i))).
  rewrite W_add_mod,Nat2Z.inj_succ. f_equal; lia.
Qed.
Lemma offset_injective a i j : Z.of_nat i < wordModulus -> Z.of_nat j < wordModulus ->
  offset a i = offset a j -> i=j.
Proof.
  intros I J H. apply (f_equal U) in H; unfold offset in H; rewrite !U_W in H.
  pose proof (Z.div_mod (U a+Z.of_nat i) wordModulus ltac:(unfold wordModulus; lia)) as A.
  pose proof (Z.div_mod (U a+Z.of_nat j) wordModulus ltac:(unfold wordModulus; lia)) as B.
  unfold wordModulus in *. assert (Z.of_nat i = Z.of_nat j) by lia. lia.
Qed.
Lemma putByte_same m a b : putByte m a b a = Some b.
Proof. unfold putByte; now rewrite eqb_refl. Qed.
Lemma putByte_other m a q b : q <> a -> putByte m a b q = m q.
Proof. intro H; unfold putByte. apply eqb_false in H; now rewrite H. Qed.
Lemma store_outside n m a v q :
  (forall j, (j<n)%nat -> q <> offset a j) -> store n m a v q = m q.
Proof.
  revert m a v. induction n as [|n IH]; intros m a v H; [reflexivity|].
  change (store n (putByte m a (B v)) (add a (W 1)) (v/256) q = m q).
  rewrite IH.
  - apply putByte_other. specialize (H 0%nat ltac:(lia)). now rewrite offset_zero in H.
  - intros j J. rewrite offset_next. apply H; lia.
Qed.
Fixpoint byteAt (j : nat) (v : Z) : byte :=
  match j with O=>B v | Datatypes.S j=>byteAt j (v/256) end.
Lemma store_at n m a v j : (j<n)%nat -> Z.of_nat n <= wordModulus ->
  store n m a v (offset a j) = Some (byteAt j v).
Proof.
  revert m a v j. induction n as [|n IH]; intros m a v j J N; [lia|].
  change (store n (putByte m a (B v)) (add a (W 1)) (v/256) (offset a j) = Some (byteAt j v)).
  destruct j as [|j].
  - rewrite offset_zero,store_outside.
    + apply putByte_same.
    + intros j J0. rewrite offset_next. intro E.
      assert (offset a 0 = offset a (Datatypes.S j)) as E0 by (rewrite offset_zero; exact E).
      pose proof (@offset_injective a 0 (Datatypes.S j) ltac:(unfold wordModulus; lia) ltac:(lia) E0). lia.
  - rewrite <-offset_next. cbn [byteAt]. apply IH; lia.
Qed.
Fixpoint bytesModulus (n : nat) : Z :=
  match n with O=>1 | Datatypes.S n=>256 * bytesModulus n end.
Lemma bytesModulus_pos n : 0 < bytesModulus n.
Proof. induction n; [cbn; lia|change (0<256*bytesModulus n); lia]. Qed.
Lemma load_cells n m a v :
  (forall j, (j<n)%nat -> m (offset a j) = Some (byteAt j v)) ->
  load n m a = Some (v mod bytesModulus n).
Proof.
  revert a v. induction n as [|n IH]; intros a v H.
  - change (Some 0 = Some (v mod 1)). now rewrite Z.mod_1_r.
  - assert (H0 : m a = Some (B v)).
    { specialize (H 0%nat ltac:(lia)); now rewrite offset_zero in H. }
    assert (Ht : load n m (add a (W 1)) = Some ((v/256) mod bytesModulus n)).
    { apply IH. intros j J. rewrite offset_next. exact (H (Datatypes.S j) ltac:(lia)). }
    change ((match m a,load n m (add a (W 1)) with
      | Some b,Some w=>Some (UB b+256*w) | _,_=>None end) = Some (v mod (256*bytesModulus n))).
    rewrite H0,Ht,UB_B. f_equal.
    symmetry; apply Z.rem_mul_r; [lia|apply bytesModulus_pos].
Qed.
Theorem load_store n m a v : Z.of_nat n <= wordModulus ->
  load n (store n m a v) a = Some (v mod bytesModulus n).
Proof. intro H; apply load_cells; intros; apply store_at; assumption. Qed.
Theorem load_store_word m a v : load 8 (store 8 m a (U v)) a = Some (U v).
Proof.
  rewrite load_store by (unfold wordModulus; lia).
  change (Some (U v mod wordModulus) = Some (U v)). now rewrite Z.mod_small by apply U_range.
Qed.
Theorem load_store_dword m a v : load 4 (store 4 m a (U v)) a = Some (U v mod 4294967296).
Proof. apply load_store; unfold wordModulus; lia. Qed.
Theorem store_word_frame m a v q :
  (forall j, (j<8)%nat -> q <> offset a j) -> store 8 m a (U v) q = m q.
Proof. apply store_outside. Qed.
Print Assumptions load_store_word.
End X64Memory.
