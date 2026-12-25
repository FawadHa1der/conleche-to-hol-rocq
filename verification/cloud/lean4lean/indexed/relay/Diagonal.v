(** Stabilization of the full residual syntax captures halting.
    The scope here is closed raw arrow-labelled inputs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows WeakHead LabelledProgram BottomView.
From Joint Require Scott Reduction.
From Live Require Suspend Probe.
From Peel Require Strip.
From Beta Require Batch.
From Relay Require Increase Segment SegmentStop Machine.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition stationary k y := forall m,k<=m -> Batch.reduce m y=Batch.reduce k y.
Definition stabilizes y := exists k,stationary k y.

Lemma show_step k x y : Batch.next x=Some y ->
  Batch.reduce (S k) x=EMData (Batch.reduce k y).
Proof. intro ok. cbn [Batch.reduce]. now rewrite ok. Qed.

Lemma moved k t : Arrows.scoped 0 t -> Suspend.frozen (Machine.bare k t)=false ->
  Batch.reduce (S k) (body t)<>Batch.reduce k (body t).
Proof.
  induction k as [|k ih] in t|-*;destruct t;intros sc fr.
  - cbn in sc;lia.
  - discriminate.
  - destruct (@Machine.tick t1 t2 sc) as (v & _ & next & _).
    cbn [Batch.reduce]. rewrite next. discriminate.
  - cbn in sc;lia.
  - discriminate.
  - destruct (@Machine.tick t1 t2 sc) as (v & ok & next & _).
    unfold Machine.bare in fr. cbn [Batch.reduce] in fr. rewrite next in fr.
    change (Batch.reduce (S (S k)) (body (app t1 t2))=
            Batch.reduce (S k) (body (app t1 t2)) -> False).
    rewrite (@show_step (S k) _ _ next),(@show_step k _ _ next).
    intros [=same]. exact (ih v ok fr same).
Qed.

Theorem stops k t : Arrows.scoped 0 t ->
  (stationary k (body t) <-> exists o,Machine.observe k t=Some o).
Proof.
  intro sc. rewrite Machine.instrument by exact (proj1 (@Machine.simulate k t [] [] empty_context sc)).
  unfold Machine.report. destruct (Suspend.frozen (Machine.bare k t)) eqn:frozen.
  - split.
    + intro. eexists. reflexivity.
    + intros _ m le. apply Increase.fixed;[exact le|now right].
  - split.
    + intro st. exfalso. apply (@moved k t sc frozen). apply st. lia.
    + intros [o eq]. discriminate.
Qed.

Theorem adjacent k t : Arrows.scoped 0 t ->
  (Batch.reduce (S k) (body t)=Batch.reduce k (body t) <-> stationary k (body t)).
Proof.
  intro sc. split;[|intro st;apply st;lia].
  intros eq m le. apply Increase.fixed;[exact le|]. right.
  destruct (Suspend.frozen (Machine.bare k t)) eqn:test;[exact test|].
  exfalso. exact (@moved k t sc test eq).
Qed.

Theorem universal t : Arrows.scoped 0 t ->
  (stabilizes (body t) <-> wh_halts (forget t)).
Proof.
  intro sc. rewrite <-(@Machine.halting t sc).
  split;intros [k ok];exists k;now apply stops.
Qed.

Theorem segmented t : Arrows.scoped 0 t ->
  ((exists n,SegmentStop.terminal (Segment.done n (body t))) <-> wh_halts (forget t)).
Proof. intro sc. rewrite <-SegmentStop.eventual. exact (@universal t sc). Qed.

Section Codes.
Variable colour:tm unit -> tm tree.
Hypothesis erase:forall t,forget (colour t)=t.
Definition challenge p:=colour (app p (Scott.code p)).
Definition property p:=stabilizes (body (challenge p)).
Lemma diagonal p : Arrows.scoped 0 p -> (property p <-> Scott.K p).
Proof.
  intro sc. unfold property,challenge.
  assert (ok:Arrows.scoped 0 (colour (app p (Scott.code p)))).
  { apply (proj1 (scoped_label (fun _=>tt) _ _)). change (Arrows.scoped 0 (forget (colour (app p (Scott.code p))))).
    rewrite erase. exact (conj sc (Scott.code_closed p)). }
  now rewrite (@universal _ ok),erase.
Qed.

Theorem obstruction d : Arrows.scoped 0 d -> ~Scott.answers Scott.code property d.
Proof. exact (@Scott.no_extensional_decider property diagonal d). Qed.

Theorem no_probe_classifier d : Arrows.scoped 0 d ->
  ~Scott.answers Scott.code (fun p=>Machine.seen (challenge p)) d.
Proof.
  apply Scott.no_extensional_decider. intros p sc. unfold challenge.
  assert (ok:Arrows.scoped 0 (colour (app p (Scott.code p)))).
  { apply (proj1 (scoped_label (fun _=>tt) _ _)). change (Arrows.scoped 0 (forget (colour (app p (Scott.code p))))).
    rewrite erase. exact (conj sc (Scott.code_closed p)). }
  now rewrite (@Machine.halting _ ok),erase.
Qed.
End Codes.

Print Assumptions show_step.
Print Assumptions moved.
Print Assumptions stops.
Print Assumptions adjacent.
Print Assumptions universal.
Print Assumptions segmented.
Print Assumptions diagonal.
Print Assumptions obstruction.
Print Assumptions no_probe_classifier.
