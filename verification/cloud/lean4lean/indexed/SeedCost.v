(** Cost of a finite expansion. Contracting a preceding identity
    costs one unit of depth on the current round. An alias starts
    its stored expression at the original depth on the next round. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

From Joint Require Import PrefixMatchStream PolicyPublic.
From Joint Require PrefixMatchDelta BottomAdmit BottomNormal BottomProgram
  DLeafMachine DLeafRealize SafeBeta.

From Joint Require Import LinkedDelta.

From Joint Require LinkedBeta LinkedFold LinkedTrace.

From Joint Require Import SeedGraph.

Inductive terminal :=
  | evaluate (beta:bool) (t:tm Arrows.tree)
  | sealed (z:source)
  | unsupported.
Record plan := quote { floor:nat; steps:nat; stop:terminal }.
Definition enter d q := quote (Nat.max d (floor q)) (S (steps q)) (stop q).
Definition charge (p:bool) := if p then 1 else 0.
Definition evaluate_at p t := quote (charge p) 0 (evaluate p t).
Definition apply_head p r z q :=
  let d:=S (charge p) in
  if trap r z then quote d 0 unsupported else
  if ReferenceWhnf.opens (style_of r) then enter d q
  else quote d 0 (sealed (call r z)).
Definition direct_next a q :=
  match replacement a with Some t=>evaluate_at true t | None=>q end.
Fixpoint scan p r z q :=
  match r with
  | direct a=>apply_head p r z (direct_next a q)
  | alias e s j=>apply_head p r z (scan false j z q)
  end.
Fixpoint cost p z :=
  match z with
  | seed t=>evaluate_at p t
  | named n s T u=>if ReferenceWhnf.opens s then enter (charge p) (cost false u)
                    else quote (charge p) 0 (sealed z)
  | call r u=>scan p r u (cost true u)
  end.

Definition yield env ps g f e :=
  match e with
  | evaluate p t=>core (if p then f else S f) env ps g (body t)
  | sealed z=>Accept (raw_term z)
  | unsupported=>Decline UnsupportedExpression
  end.
Definition result_at env ps g m f q :=
  if (floor q<=?f) && (steps q<?m) then yield env ps g f (stop q)
  else Decline OutOfFuel.

Lemma enter_ok env ps g m f d q : d<=f ->
  result_at env ps g (S m) f (enter d q)=result_at env ps g m f q.
Proof.
  intro le. unfold result_at. cbn [enter floor steps stop].
  replace (Nat.max d (floor q)<=?f) with (floor q<=?f) by
    (destruct (Nat.leb_spec (floor q) f),(Nat.leb_spec (Nat.max d (floor q)) f);auto;lia).
  reflexivity.
Qed.

Lemma exhausted env ps g f q : result_at env ps g 0 f q=Decline OutOfFuel.
Proof. unfold result_at. now rewrite andb_false_r. Qed.

Lemma starved env ps g m f q : f<floor q ->
  result_at env ps g m f q=Decline OutOfFuel.
Proof. intro lt. unfold result_at. now rewrite (proj2 (Nat.leb_gt _ _) lt). Qed.

Lemma minimum p r z q : S (charge p)<=floor (apply_head p r z q).
Proof.
  unfold apply_head. destruct (trap r z), (ReferenceWhnf.opens (style_of r));cbn [enter floor];lia.
Qed.

Lemma bound p z : floor (cost p z)<=2.
Proof.
  revert p. induction z as [t|n s T z ih|r z ih];intro p;cbn [cost].
  - destruct p;cbn;lia.
  - specialize (ih false). destruct p,(ReferenceWhnf.opens s);cbn [enter floor charge];lia.
  - specialize (ih true). induction r as [a|e s j next] in p|-*.
    + cbn [scan]. unfold apply_head,direct_next.
      destruct p,(trap (direct a) z),(ReferenceWhnf.opens (style_of (direct a))),(replacement a);
        cbn [enter floor charge evaluate_at];lia.
    + specialize (next false). cbn [scan]. unfold apply_head.
      destruct p,(trap (alias e s j) z),(ReferenceWhnf.opens (style_of (alias e s j)));
        cbn [enter floor charge];lia.
Qed.

Print Assumptions enter_ok.
Print Assumptions exhausted.
Print Assumptions starved.
Print Assumptions minimum.
Print Assumptions bound.
