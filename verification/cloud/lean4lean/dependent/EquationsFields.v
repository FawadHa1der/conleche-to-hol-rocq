(** Sort fields of LeanPort.DefEqInjectivity for venv_empty, relative
    only to the ConLeche.SetTheory interface. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From ConLeche Require Import SetTheory.
From Joint Require Import EquationsCodes EquationsEval.
Import ListNotations.
Set Implicit Arguments.

Section Fields.
Context {V : Type} `{ST : SetTheory V}.

Theorem pointed_sort_inv {U G u v} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VSort u) (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros HG H ls.
  destruct (@pointEq_test V ST (fun _ _ => False) ls _ _ _ _ HG H)
    as [rho [_ E]]. exact (sortCode_injective _ _ E).
Qed.

Theorem pointed_sort_forallE_inv {U G u A B} :
  VCtxWF venv_empty U G ->
  ~ VIsDefEqU venv_empty U G (VSort u) (VForallE A B).
Proof.
  intros HG H.
  destruct (@pointEq_test V ST (fun _ _ => False) [] _ _ _ _ HG H)
    as [rho [_ E]]. exact (sortCode_ne_piCode _ _ _ _ E).
Qed.

(** Each observer is interpreted throughout the entire expression.
    Fixing it before invoking soundness keeps the test valid under
    substitution, including self-application of polymorphic functions. *)
Theorem pointed_forallE_observe {U G A B A' B'} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VForallE A B) (VForallE A' B') ->
  forall (observe : V -> V -> Prop) ls,
  exists rho, pointVal observe ls G rho /\
    let test := fun T C => observe (pointEval observe ls rho T)
      (graph (fun x => pointEval observe ls (pointPush x rho) C)
             (decode (pointEval observe ls rho T))) in
    (test A B <-> test A' B').
Proof.
  intros HG H observe ls.
  destruct (pointEq_test observe ls HG H) as [rho [Hr E]].
  exists rho. split; [exact Hr|]. cbn [pointEval] in E.
  exact (piCode_observe observe E).
Qed.

(** The predicate inspecting only the tag of the domain has no
    circularity on explicit sorts. No condition on the fibres, even
    when both products are in Prop. *)
Theorem pointed_forallE_sort_domains {U G u B v B'} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G (VForallE (VSort u) B) (VForallE (VSort v) B') ->
  vlevel_equiv u v.
Proof.
  intros HG H ls.
  destruct (pointed_forallE_observe HG H (fun a _ => a = sortCode (vlevel_eval ls u)) ls)
    as [rho [_ E]]. cbn [pointEval] in E.
  apply sortCode_injective. symmetry. exact (proj1 E eq_refl).
Qed.

Theorem pointed_forallE_sort_pi_domains {U G u B A C B'} :
  VCtxWF venv_empty U G ->
  ~ VIsDefEqU venv_empty U G
      (VForallE (VSort u) B) (VForallE (VForallE A C) B').
Proof.
  intros HG H.
  destruct (pointed_forallE_observe HG H (fun a _ => a = sortCode (vlevel_eval [] u)) [])
    as [rho [_ E]]. cbn [pointEval] in E.
  exact (sortCode_ne_piCode _ _ _ _ (eq_sym (proj1 E eq_refl))).
Qed.
End Fields.
Print Assumptions pointed_sort_inv.
Print Assumptions pointed_sort_forallE_inv.
Print Assumptions pointed_forallE_observe.
Print Assumptions pointed_forallE_sort_domains.
Print Assumptions pointed_forallE_sort_pi_domains.
