(** Every ground universe instance is safe. At one free level
    variable the very same template can lose all types. On a family
    of closed term inputs the difference detects weak-head halting. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratClosed Spectrum Universal Observe Scott DiagonalSafety CollapseExact
  Unbounded Escape Promote NumericLimit Numerical PromoteSort Parametric.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation closed := (@Arrows.scoped unit 0).
Local Abbreviation prop := (VSort VLZero).

Theorem numerical_separation : numerical E /\ ~ collapsed E.
Proof. exact (conj (all_numerical wf all_numbers) incomplete). Qed.

Theorem ground_parallel G x y T : VCtxWF E 0 G -> VParRed x y ->
  VHasType E 0 G x T -> VIsDefEq E 0 G x y T.
Proof.
  intros wg red tx. pose proof (proj1 numerical_separation) as g.
  destruct (proj1 (g _ _ _ _ wg) tx) as [lx [_ lt]].
  exact (proj2 (g _ _ _ _ wg) (conj lx (conj (legal_parallel red lx) lt))).
Qed.

Lemma ground_finite u : vlevel_wf 0 u -> exists k, ceiling u = Some k.
Proof.
  intro w. exists (vlevel_eval [] u). apply ceiling_some.
  rewrite <- (vlevel_inst_params w) at 1. exact (strat_subst_eval [] u).
Qed.

Definition safe W pat x P :=
  forall z, VParRedTS E W pat [] x z -> VHasType E W [] z P.

Definition ground_safe x :=
  forall u, vlevel_wf 0 u -> forall pat P, VHasType E 0 [] P prop ->
    safe 0 pat (vinstL [u] x) P.

Definition symbolic t := Parametric.test alpha t.

Theorem initial t : closed t -> forall P, VHasType E 1 [] P prop ->
  VHasType E 1 [] (symbolic t) P.
Proof.
  intros sc P p. exact (@inert_type E 1 alpha _ _ wf (all_numbers 1)
    (Nat.lt_0_succ 0) (observe_scoped sc) p).
Qed.

Theorem every_ground_instance t : closed t -> ground_safe (symbolic t).
Proof.
  intros sc u w pat P p. unfold symbolic. rewrite test_levels.
  change (safe 0 pat (Parametric.test u t) P).
  refine (proj2 (keeps_at (full_at E 0 pat) sc wf (all_numbers 1) w p) _).
  intro h. exact (@typed_pair 0 [] u P I w (ground_finite w) p).
Qed.

Theorem symbolic_end : ~ VExprWF E 1 [] (end_at alpha).
Proof.
  intro h. destruct (proj1 (@pair_iff 1 [] alpha I (Nat.lt_0_succ 0)) h) as [k q].
  discriminate.
Qed.

Section Comparisons.
Context {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (between:between_at E 1 pat R).
Theorem symbolic_failure t : closed t ->
  ((exists y, R (symbolic t) y /\ ~ VExprWF E 1 [] y) <-> wh_halts t).
Proof.
  intro sc. unfold symbolic.
  rewrite (@failure_at E 1 pat R between alpha t sc wf (all_numbers 1) (Nat.lt_0_succ 0)).
  split; [tauto|intro h; exact (conj h symbolic_end)].
Qed.

Theorem symbolic_safe t P : closed t -> VHasType E 1 [] P prop ->
  ((forall y, R (symbolic t) y -> VHasType E 1 [] y P) <-> ~ wh_halts t).
Proof.
  intros sc p. unfold symbolic.
  rewrite (@keeps_at E 1 pat R between alpha t sc wf (all_numbers 1)
    (Nat.lt_0_succ 0) P p).
  split; [intros f h; exact (symbolic_end (ex_intro _ _ (f h)))|tauto].
Qed.

Definition instance p := symbolic (Arrows.app p (Scott.code p)).
Theorem promise p : closed p ->
  ground_safe (instance p) /\ VHasType E 1 [] (instance p) strat_bottom /\
  ((forall y, R (instance p) y -> VHasType E 1 [] y strat_bottom) <-> ~ K p).
Proof.
  intro cp. assert (sc : closed (Arrows.app p (Scott.code p))) by exact (conj cp (code_closed p)).
  split; [exact (every_ground_instance sc)|].
  split; [exact (initial sc (strat_bottom_typed E 1 []))|].
  exact (symbolic_safe sc (strat_bottom_typed E 1 [])).
Qed.

Theorem no_recognizer d : closed d ->
  ~ recognizes (fun p => forall y, R (instance p) y -> VHasType E 1 [] y strat_bottom) d.
Proof.
  refine (@no_negative_recognizer _ _ d).
  intros p cp. exact (proj2 (proj2 (promise cp))).
Qed.
End Comparisons.

Theorem explicit_escape :
  VHasType E 1 [] (symbolic identity) strat_bottom /\ ground_safe (symbolic identity) /\
  (forall pat, VWHRedS E 1 pat [] (symbolic identity) (end_at alpha)) /\
  ~ VExprWF E 1 [] (end_at alpha).
Proof.
  assert (ci:closed identity) by (cbn; lia).
  split; [exact (initial ci (strat_bottom_typed E 1 []))|].
  split; [exact (every_ground_instance ci)|].
  split; [|exact symbolic_end]. intro pat.
  exact (proj2 (endpoint_reached (head_at E 1 pat) alpha ci) identity_halts).
Qed.

Print Assumptions numerical_separation.
Print Assumptions ground_parallel.
Print Assumptions ground_finite.
Print Assumptions initial.
Print Assumptions every_ground_instance.
Print Assumptions symbolic_end.
Print Assumptions symbolic_failure.
Print Assumptions symbolic_safe.
Print Assumptions promise.
Print Assumptions no_recognizer.
Print Assumptions explicit_escape.
