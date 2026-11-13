(** Exact local state preceding the putter growth guard, including repeated
    default-count assignments and the observed live-count control word. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoPutRegion.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoPutRegion.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutState.
Definition memoLiveCount schema m := readWord m (tier0 1) (add (memoControl schema) (W 1)).
Definition memoGrowNeeded schema m :=
  U (mul (memoCount schema m) (W 3)) <? U (mul (add (memoLiveCount schema m) (W 1)) (W 4)).
Definition memoPutStart schema s := memoPutRegionState schema
  (setLoc (setLoc s 5 (memoLiveCount schema (heap s))) 6 (memoStamp schema (heap s))).
Lemma memo_put_region_heap schema s : heap (memoPutRegionState schema s)=heap s.
Proof. unfold memoPutRegionState;destruct eqb;reflexivity. Qed.
Lemma memo_put_region_base schema s : locals (memoPutRegionState schema s) 7=memoBase schema (heap s).
Proof. unfold memoPutRegionState,memoBase;destruct eqb;reflexivity. Qed.
Lemma memo_put_region_count schema s : locals (memoPutRegionState schema s) 8=memoCount schema (heap s).
Proof. unfold memoPutRegionState;destruct eqb;reflexivity. Qed.
Lemma memo_put_region_other schema s x : x<>7%nat -> x<>8%nat -> locals (memoPutRegionState schema s) x=locals s x.
Proof.
  intros X Y;unfold memoPutRegionState;destruct eqb;cbn [setLoc locals];
    rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity.
Qed.
Lemma memo_put_start_heap schema s : heap (memoPutStart schema s)=heap s.
Proof. unfold memoPutStart;rewrite memo_put_region_heap;reflexivity. Qed.
Lemma memo_put_start_other schema s x : x<>5%nat -> x<>6%nat -> x<>7%nat -> x<>8%nat ->
  locals (memoPutStart schema s) x=locals s x.
Proof.
  intros X Y Z T;unfold memoPutStart;rewrite memo_put_region_other by assumption.
  cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity.
Qed.
Lemma memo_put_start_live_count schema s : locals (memoPutStart schema s) 5=memoLiveCount schema (heap s).
Proof. unfold memoPutStart;rewrite memo_put_region_other by discriminate;reflexivity. Qed.
Lemma memo_put_start_stamp schema s : locals (memoPutStart schema s) 6=memoStamp schema (heap s).
Proof. unfold memoPutStart;rewrite memo_put_region_other by discriminate;reflexivity. Qed.
Lemma memo_put_start_count schema s : locals (memoPutStart schema s) 8=memoCount schema (heap s).
Proof. unfold memoPutStart;rewrite memo_put_region_count;reflexivity. Qed.
Print Assumptions memo_put_start_count.
End AguaLArenaMemoPutState.
