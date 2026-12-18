(** Semantic product injectivity at arbitrary levels, contexts and
    dependencies. We do not assume general DefEqInjectivity. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval EquationsDisplay EquationsLifting.
Import ListNotations.
Set Implicit Arguments.

Section Reflection.
Context {V : Type} `{ST : SetTheory V}.
Variable base : V -> V -> Prop.
Variable ls : list nat.
Local Abbreviation val := (pointEval base ls).

(** The test is quantified after the valuation. The base values of A, B
    are independent of the test. We lift rho to the displayed model, use
    the displayed soundness theorem, then read its product tag at the
    canonical point of the base product. *)
Theorem liftedPi_test {U G A B A' B' rho} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VForallE A B) (VForallE A' B') ->
  pointVal base ls G rho ->
  forall test : V -> V -> Prop,
    let probe T C := test (val rho T) (graph (fun x => val (pointPush x rho) C)
                                             (decode (val rho T))) in
    (probe A B <-> probe A' B').
Proof.
  intros HG [R H] Hr test.
  destruct (VHasType_forallE_inv VEnvWF_empty (VIsDefEq_refl_l H))
    as [[u HA] [v HB]].
  pose proof (VHasType_forallE HA HB) as Hpi.
  pose proof (pointEq_type (pointEq_sound HG Hpi) Hr) as Hm.
  pose proof (proj1 (proj2 (in_pointed Hm))) as Hf.
  pose proof (proj1 (pointEq_sound HG H Hr)) as E.
  destruct (displayVal_lift test HG Hr) as [sigma Hs].
  pose proof (proj1 (displayEq_sound HG H Hs)) as Er.
  cbn [pointEval displayEval] in Hf, E, Er.
  exact (displayPi_test base test Hf E Er).
Qed.

Theorem pointedPi_components {U G A B A' B' rho} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VForallE A B) (VForallE A' B') ->
  pointVal base ls G rho ->
  val rho A = val rho A' /\
  forall x, x ∈ˢ decode (val rho A) ->
    val (pointPush x rho) B = val (pointPush x rho) B'.
Proof.
  intros HG H Hr.
  pose proof (liftedPi_test HG H Hr (fun T F => val rho A = T /\
    graph (fun x => val (pointPush x rho) B) (decode (val rho A)) = F)) as T.
  destruct (proj1 T (conj eq_refl eq_refl)) as [E1 E2]. split; [exact E1|].
  intros x Hx. rewrite <- E1 in E2. apply (f_equal (fun g => app g x)) in E2.
  cbn beta in E2. now rewrite !(app_graph Hx) in E2.
Qed.
End Reflection.
Print Assumptions liftedPi_test.
Print Assumptions pointedPi_components.
