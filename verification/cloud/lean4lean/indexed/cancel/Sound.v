(** Soundness for every strong judgment, including all level instances
    of the three constants and the one declared rule. *)
From Cancel Require Export Interpret Constants.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Model.
Context {W : Site}.

Lemma sees_const G c ci us vs u :
  venv_constants model c = Some ci ->
  Forall (vlevel_wf (arity W)) us -> Forall (vlevel_wf (arity W)) vs ->
  length us = vc_uvars ci -> Forall2 vlevel_equiv us vs ->
  Observes W G (vinstL us (vc_type ci)) (vinstL vs (vc_type ci)) (VSort u) ->
  Observes W G (VConst c us) (VConst c vs) (vinstL us (vc_type ci)).
Proof.
  intros k h l n L Z s t E. split; [|eexists; exact (sees_left Z E)].
  pose proof (@constants W c ci us vs k h l n L) as H.
  destruct (Separate.cases k) as [[-> ->]|[[-> ->]|[-> ->]]]; exact H.
Qed.

Lemma sees_rule G df us :
  venv_defeqs model df -> Forall (vlevel_wf (arity W)) us ->
  length us = vdf_uvars df ->
  Observes W G (vinstL us (vdf_rhs df)) (vinstL us (vdf_rhs df)) (vinstL us (vdf_type df)) ->
  Observes W G (vinstL us (vdf_lhs df)) (vinstL us (vdf_rhs df)) (vinstL us (vdf_type df)).
Proof.
  intros [->|[]] h n L s t E. destruct (L _ _ E) as [K R]. split; [|exact R].
  destruct us as [|u [|i rest]]; try discriminate. inversion h; subst.
  apply (mem_extra (u:=u)); assumption.
Qed.

Theorem interpret_strong G e f A :
  VIsDefEqStrong model (arity W) G e f A -> Observes W G e f A.
Proof.
  intros H. induction H.
  - eapply good_lookup; eassumption.
  - apply sees_sym; assumption.
  - eapply sees_trans; eassumption.
  - apply sees_sort; assumption.
  - eapply sees_const; eassumption.
  - eapply sees_app; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|apply VIsDefEqStrong_defeq; eassumption
    |eassumption|eassumption|eassumption|eassumption|eassumption].
  - eapply sees_lam; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|apply VIsDefEqStrong_defeq; eassumption
    |eassumption|eassumption|eassumption].
  - eapply sees_pi; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|eassumption|eassumption].
  - eapply sees_conv; eassumption.
  - apply sees_beta; [apply VDF_beta; apply VIsDefEqStrong_defeq; eassumption|assumption].
  - eapply sees_eta; [apply VIsDefEqStrong_defeq; eassumption
    |apply VIsDefEqStrong_defeq; eassumption|apply VIsDefEqStrong_defeq; eassumption
    |eassumption|eassumption|eassumption].
  - apply sees_irrelevant; assumption.
  - apply sees_rule; assumption.
Qed.
End Model.

Print Assumptions sees_const.
Print Assumptions sees_rule.
Print Assumptions interpret_strong.
