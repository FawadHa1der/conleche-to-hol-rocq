(** In the same two-oracle strategy language as BothTotal, remove
    the regularity promise entirely. Input and output can be queried
    in either order, depending on every previous reply. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.

From Joint Require Import BothTotal BlindRowMachine SupportSurvey.
From Joint Require WinnerExact SupportMixed SupportSample SupportSpectrum.

Fixpoint freeze n (t:strategy n) v : machine n :=
  match t in strategy k return machine k with
  | return_bool b => stop b
  | ask_input xs k => query xs (fun x => freeze (k x) v)
  | ask_output xs k => query [] (fun _ => freeze (k (val xs v)) v)
  end.

Lemma frozen n (t:strategy n) u v : run (freeze t v) u = result t u v.
Proof. induction t;cbn;auto. Qed.

Definition solves d n (t:strategy n) :=
  forall u v, vlevel_wf (S d) u -> vlevel_wf (S d) v ->
    (result t u v = true <-> collapsed (env d u v)).

Theorem lower d n (t:strategy n) : solves d t -> d * 2^(d-1) <= n+d.
Proof.
  intro good. apply (@hidden_input d n (freeze t (output d)) collapsed);[now left|].
  intros u wu. rewrite frozen. apply good;[exact wu|].
  exact (proj2 (proj2 (setup wu) nameF (output d) (or_introl eq_refl))).
Qed.

Fixpoint right n (m:machine n) : strategy n :=
  match m in machine k return strategy k with
  | stop b => return_bool b
  | query xs k => ask_output xs (fun y => right (k y))
  end.

Fixpoint together n m (p:plan (machine m) n) : strategy (n+m) :=
  match p in plan _ k return strategy (k+m) with
  | finish t => right t
  | ask xs k => ask_input xs (fun x => together (k x))
  end.

Lemma run_second n (t:machine n) u v : result (right t) u v = run t v.
Proof. induction t;cbn;auto. Qed.

Lemma run_pair n m (p:plan (machine m) n) u v :
  result (together p) u v = run (follow p u) v.
Proof. induction p;cbn;auto using run_second. Qed.

Definition bound U := WinnerExact.budget U + 2^U * 2.

Theorem upper d : exists t:strategy (bound (S d)), solves d t.
Proof.
  unfold bound,WinnerExact.budget. rewrite <-SupportSurvey.budget,<-SupportSample.count.
  exists (together (SupportMixed.mixed (S d) SupportSpectrum.total)).
  intros u v a b. rewrite run_pair. exact (SupportMixed.total_mixed (valid_one a b)).
Qed.

Theorem selector d W x : vlevel_wf W x ->
  exists t:strategy (bound (S d)), forall u v,
    vlevel_wf (S d) u -> vlevel_wf (S d) v ->
    (result t u v = true <-> equal_selectors (env d u v) W x).
Proof.
  intro wf. unfold bound,WinnerExact.budget. rewrite <-SupportSurvey.budget,<-SupportSample.count.
  exists (together (SupportMixed.mixed (S d) (fun qs => SupportSpectrum.test qs x))).
  intros u v a b. rewrite run_pair. exact (SupportMixed.selector_mixed (valid_one a b) wf).
Qed.

Print Assumptions frozen.
Print Assumptions lower.
Print Assumptions run_second.
Print Assumptions run_pair.
Print Assumptions upper.
Print Assumptions selector.
