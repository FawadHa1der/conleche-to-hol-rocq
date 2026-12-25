(** Joint witnesses from an independent search over nondecreasing
    gate prices. The checker uses the concrete words only. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Slots Require Import Implement.
From Forty Require Witness.
From Zeta Require Import Enumerate JointTest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition five : graph := rev
  [[];[0];[1;1];[2;2];[3;3;3];[4;4];[5;5;5];[6;6;6;6];[7;7;7;7];
   [8;8;8;8;8];[9;9;9];[10;10];[11];[12;12;12;11;11];[13;13];[14]].
Definition four : graph := rev
  [[];[0];[1;1];[2;2];[3;3];[4;4];[5;5;5];[6;6;6];[7;7;7;7];
   [8;8;8;7];[9;9;9];[10;10;10];[11;11];[12];[12;12];[14;14;13];[15;15];[16]].

Lemma shape_five : expense five=40 /\ length five=16 /\ valid five /\ wide 5 five.
Proof. vm_compute. repeat constructor. Qed.

Lemma shape_four : expense four=40 /\ length four=18 /\ valid four /\ wide 4 four.
Proof. vm_compute. repeat constructor. Qed.

Theorem actual_five : instances five targets.
Proof.
  destruct shape_five as (_ & len & ok & _).
  intros d [<-|[<-|[<-|[<-|[]]]]].
  - exists 15. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.eager_cost. vm_compute. reflexivity.
  - exists 14. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.eager_cost. vm_compute. reflexivity.
  - exists 12. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.normal_cost. vm_compute. reflexivity.
  - exists 11. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.normal_cost. vm_compute. reflexivity.
Qed.

Theorem actual_four : instances four targets.
Proof.
  destruct shape_four as (_ & len & ok & _).
  intros d [<-|[<-|[<-|[<-|[]]]]].
  - exists 17. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.eager_cost. vm_compute. reflexivity.
  - exists 16. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.eager_cost. vm_compute. reflexivity.
  - exists 13. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Limits.normal_cost. vm_compute. reflexivity.
  - exists 12. apply Witness.realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.normal_cost. vm_compute. reflexivity.
Qed.

Theorem sixteen : capped 5 15 40 targets.
Proof.
  destruct shape_five as (cost & len & ok & width). exists five.
  split;[assumption|]. split;[lia|]. split;[split;[lia|assumption]|exact actual_five].
Qed.

Theorem eighteen : capped 4 17 40 targets.
Proof.
  destruct shape_four as (cost & len & ok & width). exists four.
  split;[assumption|]. split;[lia|]. split;[split;[lia|assumption]|exact actual_four].
Qed.

Lemma monotone k n c xs k' n' c' : k<=k' -> n<=n' -> c<=c' ->
  capped k n c xs -> capped k' n' c' xs.
Proof.
  intros a b d (gs & ok & cost & [len width] & all).
  exists gs. split;[assumption|]. split;[lia|]. split;[|assumption].
  split;[lia|]. eapply Forall_impl;[|exact width]. cbn. intros;lia.
Qed.

Print Assumptions shape_five.
Print Assumptions shape_four.
Print Assumptions actual_five.
Print Assumptions actual_four.
Print Assumptions sixteen.
Print Assumptions eighteen.
Print Assumptions monotone.
