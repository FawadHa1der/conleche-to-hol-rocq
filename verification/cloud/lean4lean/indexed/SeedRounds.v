(** Fold the exact resource test through the two kinds of references.
    A hook failure costs a round but performs no delta step. *)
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

From Joint Require Import SeedCost.

From Joint Require Import SeedStep.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:Syntax.context).
Definition matches x q := forall m f,
  run_whnf_rounds m (go mode env ps g f) x=result_at env ps g m f q.

Lemma compute p t : program g (body t) ->
  matches (start p (body t)) (evaluate_at (pending p) t).
Proof.
  intros pg [|m] f;[now rewrite exhausted|].
  rewrite local_run by assumption. destruct p,f;reflexivity.
Qed.

Lemma variable p n s T u q :
  present env n s T (raw_term u) -> matches (raw_term u) q ->
  matches (start p (const n))
    (if ReferenceWhnf.opens s then enter (charge (pending p)) q
     else quote (charge (pending p)) 0 (sealed (named n s T u))).
Proof.
  intros hit ih [|m] f;[now rewrite exhausted|].
  cbn [run_whnf_rounds]. rewrite (@bare mode env ps g p f n s T _ hit).
  destruct (Nat.leb_spec (charge (pending p)) f) as [ok|lt].
  - destruct (ReferenceWhnf.opens s).
    + rewrite enter_ok by assumption. exact (ih m f).
    + unfold result_at. cbn [floor steps stop]. rewrite (proj2 (Nat.leb_le _ _) ok). reflexivity.
  - symmetry. apply starved. destruct (ReferenceWhnf.opens s);cbn [enter floor];lia.
Qed.

Lemma apply_one p r z q :
  installed env r -> matches (EApp (rhs r) (raw_term z)) q ->
  matches (start p (raw_term (call r z))) (apply_head (pending p) r z q).
Proof.
  intros hit ih [|m] f;[now rewrite exhausted|].
  cbn [run_whnf_rounds]. rewrite application by assumption.
  destruct (Nat.leb_spec (S (charge (pending p))) f) as [ok|lt].
  - unfold inspect,apply_head. destruct (trap r z).
    + unfold result_at. cbn [floor steps stop]. rewrite (proj2 (Nat.leb_le _ _) ok). reflexivity.
    + destruct (ReferenceWhnf.opens (style_of r)).
      * rewrite enter_ok by assumption. exact (ih m f).
      * unfold result_at. cbn [floor steps stop]. rewrite (proj2 (Nat.leb_le _ _) ok). reflexivity.
  - symmetry. apply starved. exact (Nat.lt_le_trans _ _ _ lt (minimum _ _ _ _)).
Qed.

Lemma direct_call a z q : ready a ->
  (forall b,matches (start (Some b) (raw_term z)) q) ->
  matches (EApp (rhs (direct a)) (raw_term z)) (direct_next a q).
Proof.
  intros ok ih. cbn [rhs]. unfold direct_next,code,ready in *.
  destruct (replacement a) as [t|];[|apply ih].
  intros [|m] [|f];try reflexivity. apply PolicyLocal.ignore. exact ok.
Qed.

Lemma operators p r z q : installed env r ->
  (forall b,matches (start (Some b) (raw_term z)) q) ->
  matches (start p (raw_term (call r z))) (scan (pending p) r z q).
Proof.
  intros hit sub. induction r as [a|e s j ih] in p,hit|-*.
  - apply apply_one;[assumption|]. apply direct_call;[exact (proj2 hit)|assumption].
  - apply apply_one;[assumption|]. exact (ih None (proj2 hit)).
Qed.

Theorem source_cost k z : slots g k -> linked env k z ->
  forall p,matches (start p (raw_term z)) (cost (pending p) z).
Proof.
  revert k. induction z as [t|n s T u ih|r u ih];intros k sg ok p.
  - apply compute. now exists k,bottom,t.
  - apply variable;[exact (proj1 ok)|]. exact (ih 0 ltac:(intros i lt;lia) (proj2 ok) None).
  - apply operators;[exact (proj1 ok)|]. intro b. exact (ih k sg (proj2 ok) (Some b)).
Qed.
End Run.

Print Assumptions compute.
Print Assumptions variable.
Print Assumptions apply_one.
Print Assumptions direct_call.
Print Assumptions operators.
Print Assumptions source_cost.
