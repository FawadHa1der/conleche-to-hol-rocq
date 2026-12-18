(** Syntactic Π cancellation for arbitrary dependent terms.
    Extract the probe at the lifted identity. Every equality along a
    type path preserves the displayed value in one common valuation,
    even when the intermediate types do not have Π syntax. *)
From Stdlib Require Import List Relations.Relation_Operators.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsSyntax EquationsSubst EquationsFundamental
  NestFamily StratChain StratPath StratProbe.
Import ListNotations.
Set Implicit Arguments.

Section Cancellation.
Context {V : Type} `{ST : SetTheory V}.
Variable dec : forall P : Prop, {P} + {~ P}.

Lemma evalAt_path {U D A B} {test : PiProbe U D} {rho} :
  VCtxWF venv_empty U D ->
  related dec test D vsubst_id vsubst_id rho ->
  SortPath venv_empty U D A B ->
  evalAt dec test vsubst_id rho A = evalAt dec test vsubst_id rho B.
Proof.
  intros HD R H. induction H.
  - destruct H as [u H]. exact (evalAt_defeq HD R H).
  - exact (eq_trans IHclos_trans1 IHclos_trans2).
Qed.

Theorem syntactic_probe_invariant : PiProbeInvariant.
Proof.
  intros U D A B A' B' HD H test.
  destruct (@related_exists V ST dec U D test HD D vsubst_id
    (VCtxSubstEq_id (VEnvWF_closed VEnvWF_empty) HD)) as [rho R].
  pose proof (evalAt_path HD R H) as E. cbn [evalAt] in E.
  unfold syntaxPi in E. apply famCode_tag in E.
  rewrite (vsubst_ext B vsubst_id_lift), (vsubst_ext B' vsubst_id_lift),
          !vsubst_id_eq in E. exact E.
Qed.

Theorem syntactic_pi_cancellation : SortedPiCancellation venv_empty.
Proof. exact (strat_probe_direct syntactic_probe_invariant). Qed.
End Cancellation.
Print Assumptions evalAt_path.
Print Assumptions syntactic_probe_invariant.
Print Assumptions syntactic_pi_cancellation.
