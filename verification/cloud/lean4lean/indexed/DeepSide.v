(** Raise both entries of a side pair, one coordinate at a time.
    At depth at most b no constant branch can exceed the low cut.
    A query at height b+2 also reports whether the signal line is
    constant. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WinnerFocus WindowCount SignalRoute TripleRow.
From Joint Require GuardCover JointDeepBounds JointDeepRows.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation qcut h k := (S (S (bcut h k))).

Definition high h k j := focus (mask h k j true) (h+j) (qcut h k).

Lemma high_ok h k j : JointDeepBounds.short (qcut h k) (high h k j).
Proof. apply JointDeepRows.focus_ok;lia. Qed.

Definition triple b q (x y z:nat) :=
  (x=0 /\ y=0 /\ z=0) \/ (x=b-2 /\ y=q /\ z=1) \/ (x=1 /\ y=1 /\ z=q).

Section Lift.
Variables (b q:nat) (x y z:list nat).
Hypothesis room : 3<=b.
Hypothesis height : q=b+2.
Hypothesis sites : forall i,triple b q (nth i x 0) (nth i y 0) (nth i z 0).

Lemma support u :
  (val x u=0 <-> val y u=0) /\ (val x u=0 <-> val z u=0).
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i];cbn [vlevel_eval];try lia.
  - unfold vlevel_imax_nat. destruct (val x v),(val y v),(val z v);lia.
  - specialize (sites i). unfold triple in sites. lia.
Qed.

Lemma shift u n : n+depth u<=b ->
  (n+val x u<=b <-> n+val y u<=q+2 /\ n+val z u<=q+b-1).
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i] in n|-*;cbn [depth vlevel_eval];intro dep.
  - lia.
  - specialize (ih (S n) ltac:(lia)). lia.
  - specialize (ih n ltac:(lia)). specialize (jh n ltac:(lia)). lia.
  - specialize (ih n ltac:(lia)). specialize (jh n ltac:(lia)).
    pose proof (support v). unfold vlevel_imax_nat.
    destruct (val x v),(val y v),(val z v);lia.
  - specialize (sites i). unfold triple in sites. lia.
Qed.
End Lift.

Lemma entries h k j i : j<k ->
  let l:=nth i (line h k j (qcut h k)) 0 in
  let r:=nth i (high h k j) 0 in
  triple (bcut h k) (qcut h k) (nth i (GuardCover.readout h k (sidewin h k j)) 0) r l /\
  triple (bcut h k) (qcut h k) (nth i (GuardCover.readout h k (pulsewin h k j)) 0) l r.
Proof.
  intros lt. unfold high.
  change (triple (bcut h k) (qcut h k)
    (nth i (row (h+k) (token h k j true (h+j))) 0)
    (nth i (focus (mask h k j true) (h+j) (qcut h k)) 0)
    (nth i (line h k j (qcut h k)) 0) /\
    triple (bcut h k) (qcut h k)
    (nth i (row (h+k) (token h k j true (h+k))) 0)
    (nth i (line h k j (qcut h k)) 0)
    (nth i (focus (mask h k j true) (h+j) (qcut h k)) 0)).
  rewrite !at_slot,coord,members,SignalRoute.side by assumption.
  unfold triple,width. destruct (in_dec Nat.eq_dec i [h+k;h+j]) as [mem|mem];
    destruct (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));cbn [In] in mem;lia.
Qed.

Theorem side h k j u : j<k -> depth u<=bcut h k ->
  (val (GuardCover.readout h k (sidewin h k j)) u<=bcut h k <->
   val (high h k j) u<=qcut h k+2 /\ val (line h k j (qcut h k)) u<=qcut h k+bcut h k-1).
Proof.
  intros lt dep.
  exact (@shift (bcut h k) (qcut h k) (GuardCover.readout h k (sidewin h k j))
    (high h k j) (line h k j (qcut h k)) ltac:(unfold width;lia) ltac:(lia)
    (fun i=>proj1 (@entries h k j i lt)) u 0 dep).
Qed.

Theorem pulse h k j u : j<k -> depth u<=bcut h k ->
  (val (GuardCover.readout h k (pulsewin h k j)) u<=bcut h k <->
   val (line h k j (qcut h k)) u<=qcut h k+2 /\ val (high h k j) u<=qcut h k+bcut h k-1).
Proof.
  intros lt dep.
  exact (@shift (bcut h k) (qcut h k) (GuardCover.readout h k (pulsewin h k j))
    (line h k j (qcut h k)) (high h k j) ltac:(unfold width;lia) ltac:(lia)
    (fun i=>proj2 (@entries h k j i lt)) u 0 dep).
Qed.

(** Even the pair of exact high replies can hide both low decisions
    just one successor deeper. Both levels have zero price at the origin. *)
Definition live := VLMax (VLParam 1) (VLParam 2).
Definition masked := VLMax live
  (VLIMax (VLSucc (VLSucc (VLSucc (VLSucc (VLSucc VLZero))))) (VLParam 2)).

Example next_depth :
  vlevel_wf 3 live /\ vlevel_wf 3 masked /\ depth live<=5 /\ depth masked=5 /\
  val [] live=0 /\ val [] masked=0 /\
  val (high 1 1 0) live=val (high 1 1 0) masked /\
  val (line 1 1 0 6) live=val (line 1 1 0 6) masked /\
  val (GuardCover.readout 1 1 (sidewin 1 1 0)) live<=4 /\
  4<val (GuardCover.readout 1 1 (sidewin 1 1 0)) masked /\
  val (GuardCover.readout 1 1 (pulsewin 1 1 0)) live<=4 /\
  4<val (GuardCover.readout 1 1 (pulsewin 1 1 0)) masked.
Proof. vm_compute;repeat split;lia. Qed.

Print Assumptions high_ok.
Print Assumptions support.
Print Assumptions shift.
Print Assumptions entries.
Print Assumptions side.
Print Assumptions pulse.
Print Assumptions next_depth.
