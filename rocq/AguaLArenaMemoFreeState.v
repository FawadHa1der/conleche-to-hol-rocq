(** Actual repeated hash assignments for a growth free-slot search. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFreeStep.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoProbe AguaLArenaMemoFreeStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreeState.
Definition memoFreeStart s :=
  let h1:=mul (locals s 11) golden in
  let h2:=mul (add h1 (locals s 10)) golden in
  setLoc (setLoc (setLoc (setLoc s 4 h1) 4 h2) 4 (evalBin BMulHi h2 (locals s 8))) 9 (W 0).
Definition memoFreeModel array s := memoProbe (words (heap s) (tier0 array))
  (locals s 10) (locals s 11) (locals s 6) (locals s 7) (locals s 8)
  (memoHome (locals s 10) (locals s 11) (locals s 8)) (W 0).
Lemma memo_free_start_heap s : heap (memoFreeStart s)=heap s. Proof. reflexivity. Qed.
Lemma memo_free_start_other s x : x<>4%nat -> x<>9%nat -> locals (memoFreeStart s) x=locals s x.
Proof. intros X Y;unfold memoFreeStart;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity. Qed.
Lemma memo_free_start_depth s : locals (memoFreeStart s) 9=W 0. Proof. reflexivity. Qed.
Lemma memo_free_start_cursor s : locals (memoFreeStart s) 4=memoHome (locals s 10) (locals s 11) (locals s 8).
Proof. unfold memoFreeStart,memoHome;cbn [setLoc locals Nat.eqb];f_equal;f_equal;unfold add;f_equal;apply Z.add_comm. Qed.
Lemma memo_free_start_model array s : memoFreeProbeAt array (memoFreeStart s)=memoFreeModel array s.
Proof.
  unfold memoFreeProbeAt,memoFreeModel;rewrite memo_free_start_heap,memo_free_start_cursor,memo_free_start_depth.
  repeat rewrite memo_free_start_other by discriminate;reflexivity.
Qed.
Print Assumptions memo_free_start_model.
End AguaLArenaMemoFreeState.
