(** Unconditional product cancellation by semantic observation.
    In the target Γ itself, every variable is stuck. Thus reflection
    admits the identity substitution. Reading back the observation of
    a pair of product heads gives equality in Γ and in Γ,A. *)
From Joint Require Export SepInterpret.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Readback.
Context {W : Site}.

Lemma good_headless G s : Sub W G s s -> (forall i, Headless (s i)) -> Good W G s s.
Proof.
  intros S N. constructor; [exact S|exact S|].
  revert s S N. induction G as [|A G IH]; intros s S N; [exact I|].
  inversion S as [|s1 s2 Gamma C u T D Y]; subst.
  pose proof (IH _ T (fun i => N (Datatypes.S i))) as F.
  pose proof (@Build_Good W G (vsubst_tail s) (vsubst_tail s) T T F) as E.
  split; [exact F|]. split.
  - exists (evaluates W u). apply (sees_type (interpret_strong
      (VIsDefEq_strong VEnvWF_empty (VCtxSubstEq_wf T) D)) E).
  - apply mem_neutral; apply N.
Qed.

Lemma good_identity : Good W (target W) vsubst_id vsubst_id.
Proof.
  apply good_headless.
  - exact (VCtxSubstEq_id (VEnvWF_closed VEnvWF_empty) (site_wf W)).
  - intros i. apply neutral_no_wh. constructor.
Qed.

Lemma observe_sorted e f : sw W e f -> tracks W e f.
Proof.
  intros [u H].
  pose proof (sees_type (interpret_strong
    (VIsDefEq_strong VEnvWF_empty (site_wf W) H)) good_identity) as P.
  rewrite !vsubst_id_eq in P.
  apply sortG_iff in P. destruct P as [R [_ [_ K]]]. exact K.
Qed.

End Readback.

Theorem empty_sorted_pi : SortedPiCancellation venv_empty.
Proof.
  intros U G A B C D HG H.
  pose (W := {| arity := U; target := G; values := []; site_wf := HG |}).
  destruct (@observe_sorted W _ _ H) as [L _].
  destruct (L A B (wh_pi _ _)) as [C' [D' [E K]]].
  inversion E; subst; exact K.
Qed.

Theorem empty_neutral_disjoint U G n t :
  VCtxWF venv_empty U G -> Neutral n ->
  SortedEq venv_empty U G n t ->
  (forall l, t <> VSort l) /\ (forall A B, t <> VForallE A B).
Proof.
  intros HG N H.
  pose (W := {| arity := U; target := G; values := []; site_wf := HG |}).
  destruct (@observe_sorted W _ _ H) as [_ [_ [L _]]].
  pose proof (proj1 L (neutral_no_wh N)) as Q.
  split; [intros l ->|intros A B ->]; eapply Q; constructor.
Qed.

Print Assumptions good_identity.
Print Assumptions empty_sorted_pi.
Print Assumptions empty_neutral_disjoint.
