(** Cursor, count and local-variable frames of the exact clearing loop. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop.
Import ListNotations X64Words AguaL AguaLArenaSlots AguaLArenaGrowZeroCode AguaLArenaGrowZeroLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowZeroState.
Lemma eight_unsigned : U (W 8)=8. Proof. reflexivity. Qed.
Local Opaque U W add sub.
Lemma zero_step_other sa s j : j<>7%nat -> j<>8%nat ->
  locals (growZeroStep sa s) j=locals s j.
Proof.
  intros Seven Eight; cbn [growZeroStep setLoc setHeap locals];
    rewrite (proj2 (Nat.eqb_neq j 8) Eight),(proj2 (Nat.eqb_neq j 7) Seven); reflexivity.
Qed.
Lemma zero_step_cursor sa s : U (locals s 7)+8<wordModulus ->
  U (locals (growZeroStep sa s) 7)=U (locals s 7)+8.
Proof.
  intro Room; change (U (add (locals s 7) (W 8))=U (locals s 7)+8).
  rewrite add_unsigned,eight_unsigned,Z.mod_small; [reflexivity|pose proof (U_range (locals s 7)); lia].
Qed.
Theorem zero_iterations_other sa n s j : j<>7%nat -> j<>8%nat ->
  locals (zeroIterations sa n s) j=locals s j.
Proof. revert s; induction n; intros s Seven Eight; [reflexivity|cbn [zeroIterations]; rewrite IHn,zero_step_other by assumption; reflexivity]. Qed.
Theorem zero_iterations_cursor sa n s : U (locals s 7)+8*Z.of_nat n<wordModulus ->
  U (locals (zeroIterations sa n s) 7)=U (locals s 7)+8*Z.of_nat n.
Proof.
  revert s; induction n as [|n IH]; intros s Room; [cbn [zeroIterations]; lia|].
  rewrite Nat2Z.inj_succ in Room |- *; cbn [zeroIterations].
  assert (Next:U (locals (growZeroStep sa s) 7)=U (locals s 7)+8) by (apply zero_step_cursor; lia).
  rewrite IH,Next; lia.
Qed.
Theorem zero_iterations_count sa n s : U (locals s 8)=Z.of_nat n ->
  locals (zeroIterations sa n s) 8=W 0.
Proof.
  revert s; induction n as [|n IH]; intros s Count.
  - cbn [zeroIterations]; apply U_injective; rewrite zero_unsigned; exact Count.
  - cbn [zeroIterations]; apply IH.
    change (U (sub (locals s 8) (W 1))=Z.of_nat n).
    rewrite sub_unsigned,one_unsigned,Count,Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat n)-1) with (Z.of_nat n) by lia.
    rewrite Z.mod_small; [reflexivity|pose proof (U_range (locals s 8)); rewrite Count,Nat2Z.inj_succ in H; lia].
Qed.
Print Assumptions zero_iterations_count.
End AguaLArenaGrowZeroState.
