(** The common subproblem at the first boundary. A rejection
    excludes all smaller row and width bounds as well. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From LeanPort Require Import WhnfPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Slots Require Import Implement.
From Zeta Require Enumerate Prune.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Example eleven : Prune.possible 31 11 31 [1%N] 99999=false.
Proof. vm_compute. reflexivity. Qed.
Example twelve : Prune.possible 4 12 31 [1%N] 99999=false.
Proof. vm_compute. reflexivity. Qed.
Example fourteen : Prune.possible 3 14 31 [1%N] 99999=false.
Proof. vm_compute. reflexivity. Qed.

Lemma bound k r gs : Prune.possible k r 31 [1%N] 99999=false ->
  valid gs -> Enumerate.wide k gs -> expense gs<=31 ->
  In (Nat.pred normal_whnf_rounds) (scores gs) -> r<length gs.
Proof.
  intros no good width cost mem.
  assert (eq:N.of_nat (Nat.pred normal_whnf_rounds)=99999%N)
    by (pose proof Limits.normal_cost;lia).
  exact (@Prune.reject k r 31 gs (Nat.pred normal_whnf_rounds) ltac:(now rewrite eq) good width cost mem).
Qed.

Print Assumptions eleven.
Print Assumptions twelve.
Print Assumptions fourteen.
Print Assumptions bound.
