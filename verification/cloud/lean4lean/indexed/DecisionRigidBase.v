(** Neutral family applications cannot be products. Unlike cancellation
    this is a negative property, so forward transport suffices. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratNeutral Injectivity PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace IndexedDecl IndexedHistory IndexedDelta IndexedExtension.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition disjoint E f := forall U G x A B, VCtxWF E U G ->
  ~ VIsDefEqU E U G (VApp f x) (VForallE A B).

Lemma neutral E pat i : PatternParamsFor E pat -> disjoint E (VBVar i).
Proof.
  intros pp U G x A B ctx [T eq].
  destruct (VIsDefEq_reduce_forallE pp ctx eq) as [C [D steps]].
  destruct (strat_neutral_steps (VWHRedS_parRedS steps)) as [y [bad _]].
  discriminate.
Qed.

Lemma through_constant E c ci F f :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some F ->
  (forall idx depth, disjoint E (erase_c c idx depth f)) -> disjoint F f.
Proof.
  intros wf ty add old U G x A B ctx [T eq].
  destruct (ac_forward_ctx_exists wf ty add ctx) as [eg [vg [_ sg]]].
  destruct (ac_forward_exists wf ty add eq) as [ee [ve [_ [_ [_ se]]]]].
  set (es := eg ++ ee). set (vs := edge_endpoints es).
  pose proof (ac_edges_valid_app vg ve) as vv. fold es in vv.
  pose proof (ac_verts_valid_endpoints vv) as vert. fold vs in vert.
  pose proof (sg es vs (incl_appl _ (incl_refl _)) vv vert (@edge_endpoints_in es)) as ctx'.
  pose proof (se es vs (incl_appr _ (incl_refl _)) vv vert (@edge_endpoints_in es)) as eq'.
  cbn [erase_c] in eq'. exact (old _ _ _ _ _ _ _ ctx' (ex_intro _ _ eq')).
Qed.

Lemma through_definition E dv F f :
  VEnvWF E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  disjoint E (vunfold_const (vdv_name dv) (vdv_value dv) f) ->
  disjoint (venv_add_defeq F (vdef_to_defeq dv)) f.
Proof.
  intros wf ty add old U G x A B ctx [T eq].
  exact (old _ _ _ _ _ (ad_forward_ctx wf ty add ctx)
    (ex_intro _ _ (ad_forward wf ty add eq))).
Qed.

Lemma theory E F f : IncludedTheory F E -> disjoint E f -> disjoint F f.
Proof.
  intros toE h U G x A B ctx [T eq].
  exact (h _ _ _ _ _ (theory_context toE ctx) (ex_intro _ T (toE _ _ _ _ _ eq))).
Qed.

Print Assumptions neutral.
Print Assumptions through_constant.
Print Assumptions through_definition.
Print Assumptions theory.
