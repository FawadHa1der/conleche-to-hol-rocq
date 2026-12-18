(** Identity substitution into an arbitrary syntactic target with
    neutral spine observations. *)
From Joint Require Export SepSpineInterpret.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Readback.
Context {W : Site}.

Lemma good_spine G s : Sub W G s s -> (forall i, Mirror W (s i) (s i)) -> Good W G s s.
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
  apply good_spine.
  - exact (VCtxSubstEq_id (VEnvWF_closed VEnvWF_empty) (site_wf W)).
  - intros i. apply mirror_var.
Qed.

Theorem observe_spines x y A : eqw W x y A -> Mem W A x y.
Proof.
  intros H.
  pose proof (proj1 (interpret_strong
    (VIsDefEq_strong VEnvWF_empty (site_wf W) H) good_identity)) as P.
  rewrite !vsubst_id_eq in P. exact P.
Qed.
End Readback.

Print Assumptions good_identity.
Print Assumptions observe_spines.
