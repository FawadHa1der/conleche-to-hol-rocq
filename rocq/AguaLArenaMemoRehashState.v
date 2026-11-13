(** Relating the actual rehash locals and saved-record probe to the finite
    memory model, without assuming an invariant about successful reinsertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoFreeState
  AguaLArenaMemoMovePrepare AguaLArenaMemoMoveBlock AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoFreeState
  AguaLArenaMemoMovePrepare AguaLArenaMemoMoveBlock AguaLArenaMemoRehashCode AguaLArenaMemoRehashModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoRehashState.
Definition memoRehashAt array s := memoRehash array (locals s 6) (locals s 7) (locals s 8)
  (locals s 3) (locals s 5) (heap s).
Definition memoRehashNext s := setLoc s 3 (add (locals s 3) (W 1)).
Theorem memo_rehash_advance p k s : step p k memoRehashAdvance s=Ok(Normal,memoRehashNext s).
Proof. reflexivity. Qed.
Theorem memo_rehash_next_heap s : heap (memoRehashNext s)=heap s. Proof. reflexivity. Qed.
Theorem memo_rehash_next_cursor s : locals (memoRehashNext s) 3=add (locals s 3) (W 1). Proof. reflexivity. Qed.
Theorem memo_rehash_next_other s x : x<>3%nat -> locals (memoRehashNext s) x=locals s x.
Proof. intro X;unfold memoRehashNext;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X);reflexivity. Qed.
Theorem memo_move_probe_model array s : memoMoveProbe array s=
  memoSlotProbe array (heap s) (memoRecordWord array (heap s) (locals s 3) 1)
    (memoRecordWord array (heap s) (locals s 3) 2) (locals s 6) (locals s 7) (locals s 8).
Proof.
  unfold memoMoveProbe,memoFreeModel,memoSlotProbe.
  rewrite memo_move_start_heap,memo_move_start_key1,memo_move_start_key2.
  repeat rewrite memo_move_start_other by discriminate;reflexivity.
Qed.
Print Assumptions memo_move_probe_model.
End AguaLArenaMemoRehashState.
