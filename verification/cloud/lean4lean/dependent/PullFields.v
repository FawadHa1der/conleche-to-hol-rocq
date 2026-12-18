(** Fields 1 and 3 for pure environments and for declaration traces
    admitted by PullTrace. There are no model parameters. *)
From LeanPort Require Import EnvDeclTheory InjectivityPreservation.
From Joint Require Import Pullback PullTrace SepFields.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record SortFields (E : VEnv) : Prop := {
  sf_sort : forall U G u v, VCtxWF E U G ->
    VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v;
  sf_pi : forall U G u A B, VCtxWF E U G ->
    ~ VIsDefEqU E U G (VSort u) (VForallE A B)
}.

Theorem pull_sort_fields E F : Pull E F -> SortFields F -> SortFields E.
Proof.
  intros sim [sort pi]. constructor.
  - intros U G u v wg [T h].
    destruct (sim _ _ _ _ _ wg h) as [f [K [cf [wk eq]]]].
    rewrite !(cm_sort cf) in eq.
    exact (sort _ _ _ _ wk (ex_intro _ _ eq)).
  - intros U G u A B wg [T h].
    destruct (sim _ _ _ _ _ wg h) as [f [K [cf [wk eq]]]].
    rewrite (cm_sort cf), (cm_pi cf) in eq.
    exact (pi _ _ _ _ _ wk (ex_intro _ _ eq)).
Qed.

Lemma empty_sort_fields : SortFields venv_empty.
Proof. exact (@Build_SortFields _ (@empty_sort_inv) (@empty_sort_forallE_inv)). Qed.

Theorem pure_sort_fields E : VEnvPureWF E -> SortFields E.
Proof. intro p. exact (pull_sort_fields (pull_pure p) empty_sort_fields). Qed.

Theorem trace_sort_fields ds E : PullTrace ds E -> SortFields E.
Proof. intro tr. exact (pull_sort_fields (pull_trace tr) empty_sort_fields). Qed.

Theorem checked_trace_sort_fields ds E :
  VEnvDeclsWF ds E -> forallb no_fresh_equations ds = true -> SortFields E.
Proof. intros tr safe. exact (trace_sort_fields (pull_checked_trace tr safe)). Qed.

Corollary eq_quot_sort_fields :
  exists E, VEnvDeclsWF [VDQuot; VDInduct eqInductDecl] E /\
    venv_defeqs E quotDefEq /\ SortFields E.
Proof.
  destruct pull_eq_quotient as [E [tr [q sim]]].
  exists E. exact (conj tr (conj q (pull_sort_fields sim empty_sort_fields))).
Qed.

Corollary pure_sort_inv {E U G u v} :
  VEnvPureWF E -> VCtxWF E U G ->
  VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v.
Proof. intro p. exact (@sf_sort E (pure_sort_fields p) U G u v). Qed.

Corollary pure_sort_forallE_inv {E U G u A B} :
  VEnvPureWF E -> VCtxWF E U G ->
  ~ VIsDefEqU E U G (VSort u) (VForallE A B).
Proof. intro p. exact (@sf_pi E (pure_sort_fields p) U G u A B). Qed.

Print Assumptions pull_sort_fields.
Print Assumptions pure_sort_fields.
Print Assumptions trace_sort_fields.
Print Assumptions checked_trace_sort_fields.
Print Assumptions eq_quot_sort_fields.
Print Assumptions pure_sort_inv.
Print Assumptions pure_sort_forallE_inv.
