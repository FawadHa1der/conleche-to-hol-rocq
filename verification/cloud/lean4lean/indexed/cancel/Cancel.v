(** Unconditional product cancellation by semantic observation.
    In the target Γ itself, every variable is stuck. Thus reflection
    admits the identity substitution. Reading back the observation of
    a pair of product heads gives equality in Γ and in Γ,A. *)
From LeanPort Require Import PatternConfluence.
From Cancel Require Export Sound Strength.
From Joint Require MotiveDeclHistory.
From Joint Require Import StratReduction StrengthClosed.
From Reach Require Pull Retract Gap Probe.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Readback.
Context {W : Site}.

Lemma good_headless G s : OpenSite W -> Sub W G s s -> (forall i, Headless (s i)) -> Good W G s s.
Proof.
  intros O S N. constructor; [exact S|exact S|].
  revert s S N. induction G as [|A G IH]; intros s S N; [exact I|].
  inversion S as [|s1 s2 Gamma C u T D Y]; subst.
  pose proof (IH _ T (fun i => N (Datatypes.S i))) as F.
  pose proof (@Build_Good W G (vsubst_tail s) (vsubst_tail s) T T F) as E.
  split; [exact F|]. split.
  - exists (evaluates W u). apply (sees_type (interpret_strong
      (VIsDefEq_strong Retract.wf (VCtxSubstEq_wf T) D)) E).
  - apply mem_neutral; [exact O|apply N|apply N].
Qed.

Lemma good_identity : Good W (target W) vsubst_id vsubst_id.
Proof.
  destruct (target W) as [|a rest] eqn:t.
  { pose proof (VCtxSubstEq_id (VEnvWF_closed Retract.wf) (site_wf W)) as sub.
    rewrite t in sub. constructor; [unfold Sub; rewrite t; exact sub|
      unfold Sub; rewrite t; exact sub|exact I]. }
  rewrite <- t. apply good_headless.
  - unfold OpenSite. rewrite t. discriminate.
  - exact (VCtxSubstEq_id (VEnvWF_closed Retract.wf) (site_wf W)).
  - intros i. intros h X; inversion X.
Qed.

Lemma observe_sorted e f : sw W e f -> tracks W e f.
Proof.
  intros [u H].
  pose proof (sees_type (interpret_strong
    (VIsDefEq_strong Retract.wf (site_wf W) H)) good_identity) as P.
  rewrite !vsubst_id_eq in P.
  apply sortG_iff in P. destruct P as [R [_ [_ K]]]. exact K.
Qed.

End Readback.

Theorem sorted_pi : SortedPiCancellation model.
Proof.
  intros U G A B C D HG H.
  pose (W := {| arity := U; target := G; values := []; site_wf := HG |}).
  destruct (@observe_sorted W _ _ H) as [L _].
  destruct (L A B (wh_pi _ _)) as [C' [D' [E K]]].
  inversion E; subst; exact K.
Qed.

Theorem sorted_sorts : SortedSortInjectivity model.
Proof.
  intros U G u v wg [s eq].
  intro vals. destruct (@observe_sorted
    {| arity := U; target := G; values := vals; site_wf := wg |} _ _ (ex_intro _ s eq))
    as [_ [_ [_ K]]]. exact (tag_sort_inv K).
Qed.

Theorem product_cancellation U G A B C D :
  VCtxWF model U G -> VIsDefEqU model U G (VForallE A B) (VForallE C D) ->
  SortedEq model U G A C /\ SortedEq model U (A::G) B D.
Proof.
  intros wg h. exact (@sorted_pi U G A B C D wg
    (strat_cast_pi Retract.wf sorted_sorts sorted_pi wg h)).
Qed.

Theorem product_depth U G A B C D V V' n n' :
  VCtxWF model U G ->
  VIsDefEqU model U G (VForallE A B) (VForallE C D) ->
  VHasTypeStratified model U G (VForallE A B) V true n ->
  VHasTypeStratified model U G (VForallE C D) V' true n' ->
  (exists u, VIsDefEq model U G A C (VSort u) /\
    VHasTypeStratified model U G A (VSort u) true n) /\
  (exists v, VIsDefEq model U (A::G) B D (VSort v) /\
    VHasTypeStratified model U (A::G) B (VSort v) true n /\
    VHasTypeStratified model U (C::G) D (VSort v) true n').
Proof. exact (@strat_pi_inversion model Retract.wf sorted_sorts sorted_pi U G A B C D V V' n n'). Qed.

Theorem last_field : DefEqInjectivity model <-> constant_bottom_faithful model.
Proof. rewrite Pull.remaining. split; [tauto|intro h; exact (conj sorted_pi h)]. Qed.

Theorem only_residual : DefEqInjectivity model <-> residual.
Proof. rewrite remaining. split; [tauto|intro h; exact (conj sorted_pi h)]. Qed.

Theorem certified_iff : MotiveDeclHistory.certifiable Probe.base <-> constant_bottom_faithful model.
Proof. rewrite Gap.exact_premise. exact last_field. Qed.

Theorem admission : constant_bottom_faithful model -> ~Gap.preserves.
Proof. intro h. exact (Gap.conditional (proj2 last_field h)). Qed.

Print Assumptions good_headless.
Print Assumptions good_identity.
Print Assumptions observe_sorted.
Print Assumptions sorted_pi.
Print Assumptions sorted_sorts.
Print Assumptions product_cancellation.
Print Assumptions product_depth.
Print Assumptions last_field.
Print Assumptions only_residual.
Print Assumptions certified_iff.
Print Assumptions admission.
