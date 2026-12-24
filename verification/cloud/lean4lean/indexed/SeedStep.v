(** Inspect the next head after zero or one pending identity beta.
    The native test precedes the transparency decision. *)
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

Definition start (p:option Arrows.tree) x :=
  match p with None=>x | Some T=>EApp (body (ident T)) x end.
Definition pending (p:option Arrows.tree) :=
  match p with None=>false | Some _=>true end.
Definition inspect r z :=
  if trap r z then Decline UnsupportedExpression
  else Accept (if ReferenceWhnf.opens (style_of r)
    then WhnfContinue (EApp (rhs r) (raw_term z))
    else WhnfDone (raw_term (call r z))).

Section Step.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:Syntax.context).

Lemma bare p f n s T x : present env n s T x ->
  go mode env ps g f (start p (const n))=
    if charge (pending p)<=?f
    then Accept (if ReferenceWhnf.opens s then WhnfContinue x else WhnfDone (const n))
    else Decline OutOfFuel.
Proof.
  intro hit. destruct p as [b|];[destruct f;[reflexivity|]|].
  - pose proof (@PolicyHead.bare env n s _ x hit (checker_mode mode (S f) env ps) (S f) ps g) as step.
    unfold PolicyLocal.step,whnf_round_step in *. exact step.
  - exact (@PolicyHead.bare env n s _ x hit (checker_mode mode f env ps) f ps g).
Qed.

Lemma first f r z : installed env r ->
  go mode env ps g (S f) (raw_term (call r z))=inspect r z.
Proof.
  intro ok. pose proof (found_head ok) as hit. pose proof (SeedGraph.hook r z) as eq.
  unfold inspect. destruct (trap r z).
  - exact (@PolicyHead.blocked env (label r) (style_of r) _ (rhs r) hit mode f ps g (raw_term z) eq).
  - exact (@PolicyHead.call env (label r) (style_of r) _ (rhs r) hit mode f ps g (raw_term z) eq).
Qed.

Lemma application p f r z : installed env r ->
  go mode env ps g f (start p (raw_term (call r z)))=
    if S (charge (pending p))<=?f then inspect r z else Decline OutOfFuel.
Proof.
  intro ok. destruct p as [b|];destruct f as [|f];try reflexivity;[|now apply first].
  destruct f as [|f];[reflexivity|].
  pose proof (@first (S f) r z ok) as one. pose proof (found_head ok) as hit.
  unfold PolicyLocal.step,whnf_round_step in one |- *.
  change (whnf_core_step _ _ _ _ _ _ (start _ _)) with
    (whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g (raw_term (call r z))).
  cbn [raw_term] in one |- *. unfold const in one |- *.
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode f ps false g _).
  rewrite (@PolicyHead.rebuilt env _ _ _ _ hit mode (S f) ps false g _) in one. exact one.
Qed.

Lemma local_run p x f m : program g x ->
  run_whnf_rounds (S m) (go mode env ps g f) (start p x)=
  core (if pending p then f else S f) env ps g x.
Proof.
  intro pg. destruct p as [b|].
  - destruct f;[reflexivity|]. now apply PolicyLocal.beta.
  - pose proof (@PolicyCore.stable mode env ps env ps g (S f) x pg) as eq.
    rewrite PolicyCore.expand_core in eq. cbn [start pending].
    destruct (@core_sound env ps g (S f) x pg) as [no|(y & yes & _ & quiet)].
    + rewrite no in eq |- *. apply run_whnf_rounds_decline.
      unfold PolicyLocal.step,whnf_round_step. now rewrite eq.
    + rewrite yes in eq |- *. cbn [run_whnf_rounds]. unfold PolicyLocal.step.
      now rewrite (quiet_finish quiet eq).
Qed.
End Step.

Print Assumptions bare.
Print Assumptions first.
Print Assumptions application.
Print Assumptions local_run.
