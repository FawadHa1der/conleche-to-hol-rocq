(** Declarative characterization of executable inference and checking
    in a certified prefix. Only judgments for visible constants are
    needed. No claim that transparently unfolding them succeeds. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.

From Joint Require SeedDelta.
From Joint Require Import SeedGraph SeedInfer.

Lemma success r z G b :
  snd (cost (call r z) G)=returns b <->
    b=cod (signature r) /\ exists a, snd (cost z G)=returns a /\
      BottomCompare.same (dom (signature r)) a=true.
Proof.
  cbn [cost supplied]. destruct (cost z G) as [x [a|d]];cbn [supplied fst snd].
  - destruct (BottomCompare.same (dom (signature r)) a) eqn:eq.
    + split;[intro H;injection H as <-;split;[reflexivity|now exists a]|intros [-> _];reflexivity].
    + split;[discriminate|intros [_ (a' & hit & good)];congruence].
  - split;[discriminate|intros [_ (a' & hit & _)];discriminate].
Qed.

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Variable G:list Arrows.tree.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let inj:=safe state.
Let g:=telescope G.
Let ok:=valid wf 0 G.

Lemma sound z k a : linked env k z -> snd (cost z G)=returns a ->
  VHasType E 0 g (view z) (A a).
Proof.
  revert a. induction z as [t|n s T u ih|r u ih];intros a hit yes.
  - apply (@BottomProgram.accepted E wf inj 0 G t a).
    rewrite <-BottomCost.source. unfold meaning. cbn [cost] in yes. now rewrite yes.
  - cbn [cost snd] in yes. injection yes as <-.
    exact (@SeedDelta.constant env tr E G state n s T _ (proj1 hit)).
  - destruct hit as [ins rest]. apply success in yes as [-> (b & ret & eq)].
    apply BottomCompare.agrees in eq. apply BottomWorld.same in eq.
    assert (arg:VHasType E 0 g (view u) (A (dom (signature r)))) by
      (rewrite eq;exact (ih b rest ret)).
    pose proof (@SeedDelta.constant env tr E G state _ _ _ _ (found_head ins)) as op.
    unfold arrow in op. rewrite fork in op.
    pose proof (VHasType_app op arg) as app. now rewrite BottomWorld.fixed in app.
Qed.

Lemma recover z k : linked env k z ->
  VExprWF E 0 g (view z) -> exists a,snd (cost z G)=returns a.
Proof.
  induction z as [t|n s T u ih|r u ih];intros hit good.
  - apply (@BottomProgram.inhabits E wf inj 0 G t) in good.
    rewrite <-BottomCost.source in good. unfold meaning in good. cbn [cost].
    destruct (snd (analyze G t));[now eexists|contradiction].
  - now exists T.
  - destruct hit as [ins rest]. destruct good as [Y ty].
    pose proof (@SeedDelta.argument env tr E G state r (view u) Y ins ty) as arg.
    destruct (ih rest (ex_intro _ _ arg)) as [a yes]. exists (cod (signature r)). apply success.
    split;[reflexivity|]. exists a. split;[assumption|apply BottomCompare.agrees].
    exact (proj1 (@rigid E wf inj 0 _ (dom (signature r)) a ok)
      (VIsDefEq_uniqU wf inj ok arg (@sound u k a rest yes))).
Qed.

Theorem principal z k Y : linked env k z ->
  (VHasType E 0 g (view z) Y <->
   exists a,snd (cost z G)=returns a /\ VIsDefEqU E 0 g (A a) Y).
Proof.
  intro all. split.
  - intro ty. destruct (@recover z k all (ex_intro _ _ ty)) as [a hit].
    exists a. split;[assumption|exact (VIsDefEq_uniqU wf inj ok (@sound z k a all hit) ty)].
  - intros (a & hit & eq). exact (VDF_defeqDF (VIsDefEqU_of_l wf inj ok eq (formed wf 0 g a))
      (@sound z k a all hit)).
Qed.

Theorem accepted z k c : linked env k z ->
  (BottomCheck.decision (cost z G) c=Accept tt <->
   VHasType E 0 g (view z) (A c)).
Proof.
  intro all. rewrite (@principal z k (A c) all).
  unfold BottomCheck.decision. destruct (snd (cost z G)) as [a|e].
  - unfold require. destruct (BottomCompare.same a c) eqn:test.
    + split;[intro;exists a;split;[reflexivity|]|reflexivity].
      apply (@rigid E wf inj 0 _ a c ok). now apply BottomCompare.agrees.
    + split;[discriminate|]. intros [b [eq rel]]. injection eq as <-.
      apply (@rigid E wf inj 0 _ a c ok) in rel. apply BottomCompare.agrees in rel. congruence.
  - split;[discriminate|intros [a [eq _]];discriminate].
Qed.
Theorem inference z f k : linked env k z ->
  ((exists X,infer f env [] (ctx G) (raw_term z)=Accept X) <->
   S (fst (cost z G))<=f /\ VExprWF E 0 g (view z)).
Proof.
  intro hit. setoid_rewrite (@SeedInfer.inference env z G f k hit).
  destruct (Nat.leb_spec (S (fst (cost z G))) f).
  - split.
    + intros [X yes]. destruct (snd (cost z G)) as [a|e] eqn:ret;[|discriminate].
      split;[assumption|]. exact (ex_intro _ _ (@sound z k a hit ret)).
    + intros [_ v]. destruct (@recover z k hit v) as [a yes]. rewrite yes. now eexists.
  - split;[intros [X bad];discriminate|intros [bad _];lia].
Qed.

Theorem checking z c f k : linked env k z ->
  (check f env [] (ctx G) (raw_term z) (paint c)=Accept tt <->
   BottomCheck.price (cost z G) c<=f /\ VHasType E 0 g (view z) (A c)).
Proof.
  intro hit. rewrite (@SeedInfer.checking env z G c f k hit).
  rewrite <-(@accepted z k c hit).
  destruct (Nat.leb_spec (BottomCheck.price (cost z G) c) f);[tauto|].
  split;[discriminate|intros [bad _];lia].
Qed.
End History.

Print Assumptions success.
Print Assumptions sound.
Print Assumptions recover.
Print Assumptions principal.
Print Assumptions accepted.
Print Assumptions inference.
Print Assumptions checking.
