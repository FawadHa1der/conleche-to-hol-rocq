(** The raw one-unit gap persists through the public checker,
    including its two initial inferences and type comparison. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.
From Joint Require Import BottomRaw.
From Joint Require Import BottomRawBound.
From Joint Require BottomRawChain BottomRawSharp AtomCost BottomCost BottomInfer.
From Joint Require Import BottomRawSharp BottomRawChecked.
Import AtomCost BottomCost.

Lemma chain d G c : (d=0 -> nth_error G 0=Some base) ->
  exists m, analyze G (arm d c)=(m,returns (tower d)) /\ m<=1.
Proof.
  revert G. induction d as [|d ih];intros G slot.
  - specialize (slot eq_refl). destruct c.
    + exists 1. unfold arm,delay. cbn [analyze]. now rewrite slot.
    + exists 0. cbn [arm analyze]. rewrite slot. auto.
  - destruct (ih (base::G) ltac:(reflexivity)) as [m [step le]].
    exists (Nat.max 1 m). split;[cbn [arm analyze];now rewrite step|lia].
Qed.

Lemma ready d : 1<=d -> exists i,
  analyze [] (middle d)=(i,returns (tower d)) /\ S i<=d+2.
Proof.
  intro pos. destruct (@chain d [] false ltac:(intro;lia)) as [m [input le]].
  exists (Nat.max 1 (Nat.max m (self (tower d)))).
  split;[|pose proof (cheap d);lia]. unfold middle,delay.
  change (apply_cost (1,returns (arr (tower d) (tower d)))
    (analyze [] (arm d false))=
    (Nat.max 1 (Nat.max m (self (tower d))),returns (tower d))).
  rewrite input. unfold apply_cost,supplied,self. cbn [fst snd].
  rewrite (proj2 (BottomCompare.agrees _ _) eq_refl).
  now rewrite !Nat.max_assoc,Nat.max_id.
Qed.

Lemma at_fuel env t f a i : analyze [] t=(i,returns a) -> S i<=f ->
  BottomRawChecked.reads env [] t f a.
Proof.
  intros source le. unfold BottomRawChecked.reads. rewrite BottomInfer.public,source.
  cbn [fst snd]. now rewrite (proj2 (Nat.leb_le _ _) le).
Qed.

Theorem precise env d : 1<=d ->
  BottomRawChecked.walk env [] (d+2) (arm d false) [middle d] (arm d true) /\
  BottomRawChecked.check env [] (arm d false) (arm d true) (d+2)=Decline OutOfFuel /\
  BottomRawChecked.check env [] (arm d false) (arm d true) (S (d+2))=Accept tt.
Proof.
  intro pos.
  assert (endpoints : forall c, BottomRawChecked.reads env [] (arm d c) (d+2) (tower d)).
  { intro c. destruct (@chain d [] c ltac:(intro;lia)) as [i [ok le]].
    eapply at_fuel;[exact ok|lia]. }
  destruct (@ready d pos) as [j [source enough]].
  pose proof (@at_fuel env (middle d) _ _ _ source enough) as inner.
  assert (bound : self (tower d)<=d+2) by (pose proof (cheap d);lia).
  assert (route : BottomRawChecked.walk env [] (d+2) (arm d false) [middle d] (arm d true)).
  { split.
    - eapply BottomRawChecked.last;[apply endpoints|exact inner|exact bound|].
      now rewrite (@left_leg d pos).
    - eapply BottomRawChecked.last;[exact inner|apply endpoints|exact bound|].
      now rewrite (@right_leg d pos). }
  split;[exact route|]. split;[|apply (BottomRawChecked.path route)].
  unfold BottomRawChecked.check,check_defeq. rewrite !endpoints. cbn [Syntax.bind].
  rewrite BottomRawChecked.convert. unfold self in bound.
  rewrite (proj2 (Nat.leb_le _ _) bound),(proj2 (BottomCompare.agrees _ _) eq_refl).
  cbn [Syntax.bind require].
  rewrite (@BottomRaw.public env [] _ _ _ _
    (proj1 (improve (endpoints false))) (proj1 (improve (endpoints true)))),direct.
  now rewrite (proj2 (Nat.leb_gt (d+3) (d+2)) ltac:(lia)).
Qed.

Theorem sharp env f : 3<=f -> exists t u v,
  BottomRawChecked.check env [] t u f=Accept tt /\
  BottomRawChecked.check env [] u v f=Accept tt /\
  BottomRawChecked.check env [] t v f=Decline OutOfFuel /\
  BottomRawChecked.check env [] t v (S f)=Accept tt.
Proof.
  intro room. pose (d:=f-2). exists (arm d false),(middle d),(arm d true).
  destruct (@precise env d ltac:(unfold d;lia)) as [[l r] other].
  replace f with (d+2) by (unfold d;lia). auto.
Qed.

Print Assumptions chain.
Print Assumptions ready.
Print Assumptions precise.
Print Assumptions sharp.
