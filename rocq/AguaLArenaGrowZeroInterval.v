(** The complete clearing loop zeros exactly its contiguous physical range,
    preserving all observations outside that range. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop
  AguaLArenaGrowZeroMemory AguaLArenaGrowZeroEffect AguaLArenaGrowZeroState.
Import ListNotations X64Words AguaL AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop
  AguaLArenaGrowZeroMemory AguaLArenaGrowZeroEffect AguaLArenaGrowZeroState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroInterval.
Local Opaque U W add sub.
Theorem zero_iterations_effect sa n s :
  U (locals s 7)+8*Z.of_nat n<wordModulus ->
  U (locals s 7)+8*Z.of_nat n<=Z.of_nat (List.length (words (heap s) (tierA sa (locals s 0)))) ->
  ZeroRange (tierA sa (locals s 0)) (heap s) (heap (zeroIterations sa n s))
    (U (locals s 7)) (U (locals s 7)+8*Z.of_nat n).
Proof.
  revert s; induction n as [|n IH]; intros s Wrap Room.
  - cbn [zeroIterations]; replace (U (locals s 7)+8*Z.of_nat 0) with (U (locals s 7)) by lia;
      apply zero_range_empty.
  - rewrite Nat2Z.inj_succ in Wrap,Room |- *; cbn [zeroIterations].
    assert (Cursor:U (locals (growZeroStep sa s) 7)=U (locals s 7)+8) by (apply zero_step_cursor; lia).
    assert (Tier:locals (growZeroStep sa s) 0=locals s 0) by reflexivity.
    assert (Sizes:forall a,List.length (words (heap (growZeroStep sa s)) a)=List.length (words (heap s) a)).
    { intro a; change (List.length (words (zeroStoresMem sa (heap s) (locals s 0) (locals s 7) zeroOffsets) a)=List.length (words (heap s) a)).
      apply zero_stores_size. }
    assert (Tail:ZeroRange (tierA sa (locals s 0)) (heap (growZeroStep sa s))
      (heap (zeroIterations sa n (growZeroStep sa s))) (U (locals s 7)+8)
      (U (locals s 7)+8*Z.succ (Z.of_nat n))).
    { specialize (IH (growZeroStep sa s)); rewrite Cursor,Tier,Sizes in IH.
      replace (U (locals s 7)+8*Z.succ (Z.of_nat n)) with (U (locals s 7)+8+8*Z.of_nat n) by lia.
      apply IH; lia. }
    eapply zero_range_compose with (mid:=U (locals s 7)+8) (m':=heap (growZeroStep sa s)); try lia.
    + apply zero_block_effect; lia.
    + exact Tail.
Qed.
Theorem grow_zero_effect p fuel sa s r t :
  exec p fuel (growZeroLoop sa) s=Ok (r,t) ->
  U (locals s 7)+8*U (locals s 8)<wordModulus ->
  U (locals s 7)+8*U (locals s 8)<=Z.of_nat (List.length (words (heap s) (tierA sa (locals s 0)))) ->
  r=Normal /\ locals t 8=W 0 /\ U (locals t 7)=U (locals s 7)+8*U (locals s 8) /\
  (forall j,j<>7%nat -> j<>8%nat -> locals t j=locals s j) /\
  ZeroRange (tierA sa (locals s 0)) (heap s) (heap t) (U (locals s 7))
    (U (locals s 7)+8*U (locals s 8)).
Proof.
  intros Run Wrap Room; destruct (grow_zero_loop p fuel sa s r t Run) as [Signal State]; subst r t.
  assert (Count:Z.of_nat (Z.to_nat (U (locals s 8)))=U (locals s 8)) by (rewrite Z2Nat.id; [reflexivity|exact (proj1 (U_range _))]).
  split; [reflexivity|]; split; [apply zero_iterations_count; symmetry; exact Count|].
  split; [rewrite zero_iterations_cursor,Count by (rewrite Count; exact Wrap); reflexivity|].
  split; [apply zero_iterations_other|].
  pose proof (zero_iterations_effect sa (Z.to_nat (U (locals s 8))) s) as Effect.
  rewrite Count in Effect; apply Effect; assumption.
Qed.
Print Assumptions grow_zero_effect.
End AguaLArenaGrowZeroInterval.
