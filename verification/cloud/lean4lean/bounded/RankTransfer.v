(** Universe uniqueness is a two-derivation property. A single
    translation must interpret the common expression in both derivations.
    Use the union of the context and both constant-instance graphs. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import LowRank PureMoreTransport.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition RankUnique (E : VEnv) :=
  forall U G A u v, VCtxWF E U G ->
  VHasType E U G A (VSort u) -> VHasType E U G A (VSort v) ->
  vlevel_equiv u v.

Theorem rank_selector : RankUnique selector_env.
Proof. exact (@selector_rank). Qed.

Lemma rank_included {E F} :
  IncludedTheory E F -> RankUnique F -> RankUnique E.
Proof.
  intros sub h U G A u v wg x y.
  exact (h U G A u v (theory_context sub wg) (sub _ _ _ _ _ x) (sub _ _ _ _ _ y)).
Qed.

Theorem rank_constant {E c ci F} :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some F ->
  RankUnique E -> RankUnique F.
Proof.
  intros wf typed add uniq U G A u v wg x y.
  destruct (@ac_forward_ctx_exists E c ci F wf typed add U G wg)
    as [a [va [_ g_ok]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G _ _ _ x)
    as [b [vb [_ [_ [_ x_ok]]]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G _ _ _ y)
    as [d [vd [_ [_ [_ y_ok]]]]].
  pose proof (ac_edges_valid_app va (ac_edges_valid_app vb vd)) as vedges.
  pose proof (ac_verts_valid_endpoints vedges) as vverts.
  set (edges := a ++ b ++ d) in *.
  set (verts := edge_endpoints edges) in *.
  pose proof (g_ok edges verts (incl_appl _ (incl_refl _)) vedges vverts
    (@edge_endpoints_in edges)) as g'.
  pose proof (x_ok edges verts (incl_appr _ (incl_appl _ (incl_refl _))) vedges vverts
    (@edge_endpoints_in edges)) as x'.
  pose proof (y_ok edges verts (incl_appr _ (incl_appr _ (incl_refl _))) vedges vverts
    (@edge_endpoints_in edges)) as y'.
  exact (uniq U _ _ u v g' x' y').
Qed.

Theorem rank_constants {E cs F} :
  VEnvWF E -> (forall cv, In cv cs -> VConstantWF E (vcv_const cv)) ->
  venv_add_const_vals E cs = Some F -> RankUnique E -> RankUnique F.
Proof.
  revert E. induction cs as [|c rest ih]; intros E wf wc add h.
  - cbn in add. inversion add; subst. exact h.
  - cbn in add.
    destruct (venv_add_const E (vcv_name c) (vcv_const c)) as [M|] eqn:a; [|discriminate].
    pose proof (wc c (or_introl eq_refl)) as typed.
    eapply ih; [eapply VEnvWF_add_const; eassumption| |exact add|exact (rank_constant wf typed a h)].
    intros j hj. exact (VConstantWF_mono (venv_add_const_ordered _ _ _ a)
                          (wc j (or_intror hj))).
Qed.

Print Assumptions rank_selector.
Print Assumptions rank_included.
Print Assumptions rank_constant.
Print Assumptions rank_constants.
