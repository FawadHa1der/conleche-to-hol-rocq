(** The exact memo finder preparation state and its observable key/region
    fields. Repeated assignments are retained rather than equated extensionally. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots
  AguaLArenaMemoLayout AguaLArenaMemoFindRegion.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaMemoLayout AguaLArenaMemoFindRegion.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindState.
Definition memoHashState s :=
  let h1:=mul (locals s 1) golden in
  let h2:=mul (add h1 (locals s 0)) golden in
  setLoc (setLoc (setLoc s 4 h1) 4 h2) 4 (evalBin BMulHi h2 (locals s 2)).
Definition memoStartState schema s := memoHashState (memoRegionState schema (setLoc s 3 (memoStamp schema (heap s)))).
Lemma memo_region_heap schema s : heap (memoRegionState schema s)=heap s.
Proof. unfold memoRegionState;destruct eqb;reflexivity. Qed.
Lemma memo_region_base schema s : locals (memoRegionState schema s) 6=memoBase schema (heap s).
Proof. unfold memoRegionState,memoBase;destruct eqb;reflexivity. Qed.
Lemma memo_region_count schema s : locals (memoRegionState schema s) 2=memoCount schema (heap s).
Proof. unfold memoRegionState;destruct eqb;reflexivity. Qed.
Lemma memo_region_other schema s x : x<>2%nat -> x<>6%nat -> locals (memoRegionState schema s) x=locals s x.
Proof.
  intros X Y;unfold memoRegionState;destruct eqb;cbn [setLoc locals];
    rewrite (proj2 (Nat.eqb_neq _ _) X),(proj2 (Nat.eqb_neq _ _) Y);reflexivity.
Qed.
Lemma memo_hash_heap s : heap (memoHashState s)=heap s. Proof. reflexivity. Qed.
Lemma memo_hash_other s x : x<>4%nat -> locals (memoHashState s) x=locals s x.
Proof. intro X;unfold memoHashState;cbn [setLoc locals];rewrite (proj2 (Nat.eqb_neq _ _) X);reflexivity. Qed.
Lemma memo_start_heap schema s : heap (memoStartState schema s)=heap s.
Proof. unfold memoStartState;rewrite memo_hash_heap,memo_region_heap;reflexivity. Qed.
Lemma memo_start_key1 schema s : locals (memoStartState schema s) 0=locals s 0.
Proof. unfold memoStartState;rewrite memo_hash_other,memo_region_other by discriminate;reflexivity. Qed.
Lemma memo_start_key2 schema s : locals (memoStartState schema s) 1=locals s 1.
Proof. unfold memoStartState;rewrite memo_hash_other,memo_region_other by discriminate;reflexivity. Qed.
Lemma memo_start_counter schema s : locals (memoStartState schema s) 5=locals s 5.
Proof. unfold memoStartState;rewrite memo_hash_other,memo_region_other by discriminate;reflexivity. Qed.
Lemma memo_start_stamp schema s : locals (memoStartState schema s) 3=memoStamp schema (heap s).
Proof. unfold memoStartState;rewrite memo_hash_other,memo_region_other by discriminate;reflexivity. Qed.
Lemma memo_start_base schema s : locals (memoStartState schema s) 6=memoBase schema (heap s).
Proof. unfold memoStartState;rewrite memo_hash_other by discriminate;rewrite memo_region_base;reflexivity. Qed.
Lemma memo_start_count schema s : locals (memoStartState schema s) 2=memoCount schema (heap s).
Proof. unfold memoStartState;rewrite memo_hash_other by discriminate;rewrite memo_region_count;reflexivity. Qed.
Lemma memo_start_cursor schema s : locals (memoStartState schema s) 4=memoHome (locals s 0) (locals s 1) (memoCount schema (heap s)).
Proof.
  unfold memoStartState,memoHashState;cbn [setLoc locals Nat.eqb];
    rewrite !memo_region_other by discriminate;rewrite memo_region_count;cbn [setLoc locals Nat.eqb heap].
  unfold memoHome;f_equal;f_equal;unfold add;f_equal;apply Z.add_comm.
Qed.
Print Assumptions memo_start_cursor.
End AguaLArenaMemoFindState.
