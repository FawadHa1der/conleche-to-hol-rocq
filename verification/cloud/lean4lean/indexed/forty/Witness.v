(** A single graph with forty references shared by the four policy boundaries.
    Compute the four scores over binary naturals before invoking the general
    implementation theorem. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Live Require Boundaries.
From Peel Require Family.
From Slots Require Import Implement.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition table : graph := rev
  [[]; [0]; [1]; [2;2;2]; [3;3]; [4;4]; [5;5;5;5]; [6;6;6];
   [7;7]; [8;8;8]; [9;9]; [10;10]; [11;11]; [12;12]; [13;13];
   [14]; [15;15;15;14;14]; [16;16]; [17]].

Fixpoint payN (ds:list N) (w:word) : N :=
  match w with
  | [] => 0%N
  | j::u => N.add (nth j ds 0%N) (payN ds u)
  end.

Fixpoint scoresN (gs:graph) : list N :=
  match gs with
  | [] => []
  | w::xs => let ds:=scoresN xs in ds++[N.succ (payN ds w)]
  end.

Lemma pay_ok ds w : N.of_nat (pay ds w)=payN (map N.of_nat ds) w.
Proof.
  induction w as [|j w ih];[reflexivity|]. cbn [pay payN].
  rewrite Nat2N.inj_add,ih. replace 0%N with (N.of_nat 0) by reflexivity.
  now rewrite map_nth.
Qed.

Lemma scores_ok gs : map N.of_nat (scores gs)=scoresN gs.
Proof.
  induction gs as [|w gs ih];[reflexivity|]. cbn [scores scoresN].
  rewrite map_app. cbn [map]. now rewrite Nat2N.inj_succ,pay_ok,ih.
Qed.

Lemma realize gs j d : valid gs -> j<length gs -> N.of_nat d=payN (scoresN gs) [j] ->
  exists ds,Family.instance gs j ds d.
Proof.
  intros good lt h. rewrite <-scores_ok,<-pay_ok in h.
  apply Nat2N.inj in h. subst d. exact (@Implement.implement gs j good lt).
Qed.

Lemma shape : expense table=40 /\ length table=19 /\ valid table /\
  Forall (fun w=>length w<=5) table.
Proof. vm_compute. repeat constructor. Qed.

Theorem joint : exists gs,expense gs=40 /\ length gs=19 /\
  forall d,Boundaries.targets d -> exists j ds,Family.instance gs j ds d.
Proof.
  destruct shape as (cost & len & ok & _).
  exists table. split;[exact cost|]. split;[exact len|].
  intros d [<-|[<-|[<-|[<-|[]]]]].
  - exists 18. apply realize;[exact ok|rewrite len;lia|].
    rewrite Limits.eager_cost. vm_compute. reflexivity.
  - exists 17. apply realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.eager_cost. vm_compute. reflexivity.
  - exists 15. apply realize;[exact ok|rewrite len;lia|].
    rewrite Limits.normal_cost. vm_compute. reflexivity.
  - exists 14. apply realize;[exact ok|rewrite len;lia|].
    rewrite Nat2N.inj_pred,Limits.normal_cost. vm_compute. reflexivity.
Qed.

Print Assumptions pay_ok.
Print Assumptions scores_ok.
Print Assumptions realize.
Print Assumptions shape.
Print Assumptions joint.
