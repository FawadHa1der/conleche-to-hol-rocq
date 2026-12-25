(** A reusable classification of installed observers. A round overflow
    also makes the Scott contract vacuous, this time by uniform failure. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel PatternConfluence.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine Scott Reduction.
From Bridge Require Observe.
From Live Require Twins.
From Peel Require Diagonal.
From Least Require Domain Compute Resolve Spine Trap.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation closed:=(@Arrows.scoped unit 0).

Section Site.
Variables (env:environment) (w:list name) (colour:tm unit->tm tree).
Local Abbreviation P:=(Observe.succeeds env w colour).
Local Abbreviation site:=(Observe.reflects env w colour).
Local Abbreviation flat:=(Diagonal.constant env w colour).
Local Abbreviation answers:=(Diagonal.answers env w colour).

Definition resolved (fits:Prop) y :=
  (site <-> fits /\ y=EBVar 0) /\
  (site <-> ~P Reduction.omega /\ P Spine.delay) /\
  (flat <-> ~fits \/ Resolve.constant y=true) /\
  (forall d,closed d -> (answers d <-> flat)) /\
  (fits -> Resolve.constant y=false ->
    forall z,closed z -> (P (Trap.drop (Resolve.width y) z) <-> wh_halts z)).

Lemma vacuous d : closed d -> flat -> answers d.
Proof.
  intros hd eq r cr x y cx cy.
  assert (ok:closed (Scott.test d (Scott.code r) x y)) by
    exact (conj (conj (conj hd (Scott.code_closed r)) cx) cy).
  split;intros;apply eq;assumption.
Qed.

Lemma overflow fits y : ~fits -> (forall p,closed p -> ~P p) -> resolved fits y.
Proof.
  intros bad no. assert (constant:flat) by
    (intros a b ca cb;specialize (no a ca) as na;specialize (no b cb) as nb;tauto).
  assert (failure:~site).
  { intro h. apply (no Reduction.identity ltac:(cbn;lia)).
    apply (proj2 (h Reduction.identity ltac:(cbn;lia))). exact Scott.identity_halts. }
  pose proof (no Spine.delay ltac:(cbn;lia)) as blocked.
  unfold resolved. split;[tauto|]. split;[tauto|]. split;[tauto|].
  split;[intros d hd;split;[tauto|apply vacuous;assumption]|contradiction].
Qed.

Lemma classify (fits:Prop) a u t : fits -> (forall p,forget (colour p)=p) ->
  Arrows.typed (DLeafSimple.compatible bit) [a] t u ->
  (forall p,closed p -> (P p <-> wh_halts (Arrows.sub 0 p (forget t)))) ->
  resolved fits (Compute.output [a] t).
Proof.
  intros yes erase ty law.
  pose proof (proj2 (Domain.admitted a u t (Domain.bill a u t)) (conj (le_n _) ty)) as ok.
  destruct (@Resolve.reduction a u t _ colour ok erase) as (v&same&sc&stop&local).
  assert (view:forall p,closed p -> (P p <-> wh_halts (Arrows.sub 0 p (forget v)))).
  { intros p cp. rewrite <-local,law by assumption.
    symmetry. exact (@Resolve.meaning a u t _ colour ok erase p cp). }
  assert (iff:site <-> forget v=var 0).
  { rewrite <-(@Spine.reflects (forget v) sc stop).
    split;intros h p cp;[rewrite <-view|rewrite view];auto. }
  unfold resolved. rewrite same. split.
  - rewrite iff. destruct v;cbn [body emit forget label];split;intros;try tauto;intuition congruence.
  - split.
    + rewrite iff,(view Reduction.omega),(view Spine.delay) by (cbn;lia).
      symmetry. exact (@Spine.two (forget v) sc stop).
    + destruct (@Trap.cases (forget v) sc stop) as [[n head]|[b lambda]].
      * assert (no:forall d,closed d -> ~answers d) by
          exact (@Trap.impossible P n (forget v) sc head view).
        assert (diff:~flat) by
          (intro h;apply (no Reduction.identity ltac:(cbn;lia));apply vacuous;[cbn;lia|exact h]).
        assert (neg:Resolve.constant (body v)=false) by (destruct v;try reflexivity;inversion head).
        rewrite neg. split;[intuition discriminate|]. split.
        -- intros d cd. specialize (no d cd). tauto.
        -- intros _ _. rewrite (@Resolve.length v n head). exact (@Trap.embed P n (forget v) head view).
      * assert (pos:Resolve.constant (body v)=true) by (destruct v;try discriminate;reflexivity).
        assert (constant:flat).
        { intros p q cp cq. rewrite (view _ cp),(view _ cq),lambda.
          split;intros;apply Spine.lambda. }
        rewrite pos. split;[tauto|]. split;[intros d cd;split;[tauto|now apply vacuous]|].
        intros _ bad. discriminate.
Qed.
End Site.

Print Assumptions vacuous.
Print Assumptions overflow.
Print Assumptions classify.
