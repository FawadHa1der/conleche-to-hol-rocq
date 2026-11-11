(** Exact stable heap, budget, unmarked value, key/home and caller-local
    observations after the actual reinsertion preparation. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead
  AguaLArenaReinsertPickCode.
Import X64Words AguaL AguaLArenaGrowPrepareCode AguaLArenaGrowPrepareHead AguaLArenaReinsertPickCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPickFacts.
Local Opaque U W add sub mul.
Theorem pick_heap sa kind s : heap (pickState sa kind s)=heap s.
Proof. unfold pickState; cbn [setLoc heap]; rewrite top_ready_heap; reflexivity. Qed.
Theorem pick_count sa kind s : locals (pickState sa kind s) 8=sub (locals s 8) (W 1).
Proof.
  unfold pickState; cbn [setLoc locals Nat.eqb]; rewrite top_ready_other by discriminate; reflexivity.
Qed.
Theorem pick_value sa kind s : locals (pickState sa kind s) 9=sub (locals s 9) (W 9223372036854775808).
Proof.
  unfold pickState; cbn [setLoc locals Nat.eqb]; rewrite top_ready_other by discriminate; reflexivity.
Qed.
Theorem pick_key sa kind s : locals (pickState sa kind s) 10=topKeyWord sa s.
Proof. unfold pickState; cbn [setLoc locals Nat.eqb]; rewrite top_ready_key; reflexivity. Qed.
Theorem pick_home sa kind s : locals (pickState sa kind s) 12=topHomeWord sa kind s.
Proof. unfold pickState; cbn [setLoc locals Nat.eqb]; rewrite top_ready_home; reflexivity. Qed.
Theorem pick_probe_zero sa kind s : locals (pickState sa kind s) 13=W 0.
Proof. reflexivity. Qed.
Theorem pick_other sa kind s j : j<>8%nat -> j<>9%nat -> j<>10%nat -> j<>11%nat -> j<>12%nat ->
  j<>13%nat -> j<>15%nat -> j<>16%nat -> j<>17%nat -> locals (pickState sa kind s) j=locals s j.
Proof.
  intros Count Value Key Hash Home D A B C; unfold pickState; cbn [setLoc locals].
  rewrite (proj2 (Nat.eqb_neq j 13) D),top_ready_other by assumption.
  cbn [pickHeadState setLoc locals]; rewrite (proj2 (Nat.eqb_neq j 9) Value),(proj2 (Nat.eqb_neq j 8) Count); reflexivity.
Qed.
Print Assumptions pick_other.
End AguaLArenaReinsertPickFacts.
