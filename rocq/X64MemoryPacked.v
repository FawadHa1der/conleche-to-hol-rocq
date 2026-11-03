(** Packed 32-bit fields in actual little-endian machine memory. These facts
    justify L.ld32/half32 and the two st32 half-word update cases. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64MemoryPacked.
Lemma load_add n k m a : load (n+k) m a =
  match load n m a,load k m (offset a n) with
  | Some lo,Some hi=>Some (lo+bytesModulus n*hi) | _,_=>None end.
Proof.
  revert a. induction n as [|n IH]; intro a.
  - rewrite offset_zero. cbn [Nat.add load bytesModulus].
    destruct (load k m a); [f_equal; ring|reflexivity].
  - cbn [Nat.add load]. rewrite IH,<-offset_next.
    destruct (m a), (load n m (add a (W 1))), (load k m (offset (add a (W 1)) n));
      try reflexivity.
    change (Some (UB b+256*(z+bytesModulus n*z0)) = Some (UB b+256*z+(256*bytesModulus n)*z0)).
    f_equal; ring.
Qed.
Theorem word_halves m a w : load 8 m a = Some (U w) ->
  load 4 m a = Some (U w mod 4294967296) /\
  load 4 m (offset a 4) = Some (U w/4294967296).
Proof.
  intro H. change (load (4+4) m a = Some (U w)) in H. rewrite load_add in H.
  destruct (load 4 m a) as [lo|] eqn:L; [|discriminate].
  destruct (load 4 m (offset a 4)) as [hi|] eqn:R; [|discriminate].
  pose proof (@load_range 4 m a lo L) as B.
  change (0<=lo<4294967296) in B.
  change (Some (lo+4294967296*hi) = Some (U w)) in H. injection H as H.
  change (lo+4294967296*hi=U w) in H.
  split; f_equal.
  - apply (Z.mod_unique (U w) 4294967296 hi lo); [left; exact B|lia].
  - apply (Z.div_unique (U w) 4294967296 hi lo); [left; exact B|lia].
Qed.
Lemma halves_disjoint a i j : (i<4)%nat -> (j<4)%nat -> offset a i <> offset (offset a 4) j.
Proof.
  intros I J E; rewrite offset_add in E.
  assert (i = (4+j)%nat) by (eapply offset_injective; [unfold wordModulus; lia|unfold wordModulus; lia|exact E]).
  lia.
Qed.
Lemma low_store_keeps_high m a v : load 4 (store 4 m a v) (offset a 4) = load 4 m (offset a 4).
Proof.
  apply load_ext. intros j J. apply store_outside. intros i I E.
  apply (@halves_disjoint a i j I J); symmetry; exact E.
Qed.
Lemma high_store_keeps_low m a v : load 4 (store 4 m (offset a 4) v) a = load 4 m a.
Proof.
  apply load_ext. intros i I. apply store_outside. intros j J E.
  exact (@halves_disjoint a i j I J E).
Qed.
Theorem store_low_half m a old value : load 8 m a = Some (U old) ->
  load 8 (store 4 m a (U value)) a =
  Some (U old/4294967296*4294967296 + U value mod 4294967296).
Proof.
  intro H. destruct (@word_halves m a old H) as [L R].
  change (load (4+4) (store 4 m a (U value)) a =
    Some (U old/4294967296*4294967296 + U value mod 4294967296)).
  rewrite load_add,load_store_dword,low_store_keeps_high,R.
  change (Some (U value mod 4294967296+4294967296*(U old/4294967296)) =
    Some (U old/4294967296*4294967296+U value mod 4294967296)). f_equal; ring.
Qed.
Theorem store_high_half m a old value : load 8 m a = Some (U old) ->
  load 8 (store 4 m (offset a 4) (U value)) a =
  Some (U value mod 4294967296*4294967296+U old mod 4294967296).
Proof.
  intro H. destruct (@word_halves m a old H) as [L R].
  change (load (4+4) (store 4 m (offset a 4) (U value)) a =
    Some (U value mod 4294967296*4294967296+U old mod 4294967296)).
  rewrite load_add,high_store_keeps_low,load_store_dword,L.
  change (Some (U old mod 4294967296+4294967296*(U value mod 4294967296)) =
    Some (U value mod 4294967296*4294967296+U old mod 4294967296)). f_equal; ring.
Qed.
Print Assumptions store_high_half.
End X64MemoryPacked.
