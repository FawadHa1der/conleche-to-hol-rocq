(** Only closed, independently typed endpoints involving a constant
    need to be tested. Their images must already be equal in the empty
    theory at the translated type, and the graph semantics must agree
    at every assignment. A single upper equality forces a whole tail of
    upper equalities with exactly the same endpoints and result type. *)
From Cancel Require Export TreeRules Heads.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction WeakHead.
From Joint Require Interpret EmptyKernel HiddenGraph SparseGraph ConstantGraph.
From Reach Require Pull Separate Retract.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation image := (Joint.Interpret.interpret Pull.images).
Local Abbreviation eval := (ConstantGraph.denote HiddenGraph.sorts Separate.meaning).

Definition upper U u T x y :=
  VIsDefEq model U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y)
    (VForallE (bottom_at u) T).

Definition screened U T x y :=
  VHasType model U [] x T /\ VHasType model U [] y T /\
  ~ (constant_free x /\ constant_free y) /\
  VIsDefEq venv_empty U [] (image x) (image y) (image T) /\
  (forall s, SparseGraph.eqv (eval s x) (eval s y)).

Definition typed_residual := forall U a T x y, screened U T x y ->
  forall n, exists m, n <= m /\
    (upper U (rank U m a) T x y -> VIsDefEq model U [] x y T).

Definition tail_test := forall U a T x y, screened U T x y ->
  forall n, (forall m, n <= m -> upper U (rank U m a) T x y) ->
    VIsDefEq model U [] x y T.

Lemma screen U u T x y : vlevel_wf U u ->
  VHasType model U [] x T -> VHasType model U [] y T ->
  ~ (constant_free x /\ constant_free y) ->
  VIsDefEqU model U [bottom_at u] x y -> screened U T x y.
Proof.
  intros wu tx ty c eq. pose proof (proj1 (closed_typed tx)) as cx.
  pose proof (proj1 (closed_typed ty)) as cy.
  split; [exact tx|]. split; [exact ty|]. split; [exact c|]. split.
  - exact (@EmptyKernel.empty_align U [] _ _ _ I (Pull.translate tx)
      (empty_test wu cx cy eq)).
  - exact (graph_test cx cy eq).
Qed.

Lemma upper_tail U u T x y : vlevel_wf U u ->
  VHasType model U [] x T -> VHasType model U [] y T ->
  VIsDefEqU model U [bottom_at u] x y ->
  exists a n, forall m, n <= m -> upper U (rank U m a) T x y.
Proof.
  intros wu tx ty h. destruct (cofinal wu) as (n&a&cover).
  exists a,n. intros m le. pose proof (rank_wf U m a) as w.
  pose proof (move_bottom (VEnvWF_closed Retract.wf) wu (high_wf U m) w
    (cover m le) (proj1 (closed_typed tx)) (proj1 (closed_typed ty)) h) as moved.
  destruct (bottom_type model U _ [] w) as [v d].
  exact (VDF_lamDF d (@align_eq U [bottom_at (rank U m a)] x y T
    (conj I (ex_intro _ v d)) (typed_under _ tx) moved)).
Qed.

Lemma residual_tail : typed_residual -> tail_test.
Proof.
  intros test U a T x y ok n all.
  destruct (test U a T x y ok n) as (m&le&cancel).
  exact (cancel (all m le)).
Qed.

Lemma tail_suffices : tail_test -> typed_bottom.
Proof.
  intros test U u T x y wu tx ty eq.
  assert (cases : (constant_free x /\ constant_free y) \/ ~ (constant_free x /\ constant_free y))
    by (pose proof (has_constant x); pose proof (has_constant y); tauto).
  destruct cases as [[fx fy]|uses].
  - exact (@align_eq U [] x y T I tx (@original_cut U [bottom_at u] x y
      (conj I (bottom_type model U u [] wu)) fx fy
      (proj1 (closed_typed tx)) (proj1 (closed_typed ty)) eq)).
  - destruct (upper_tail wu tx ty eq) as (a&n&all).
    exact (test U a T x y (screen wu tx ty uses eq) n all).
Qed.

Theorem typed_residual_iff : DefEqInjectivity model <-> typed_residual.
Proof.
  split.
  - intros inj U a T x y [tx [ty _]] n. exists n. split; [apply le_n|].
    exact (proj1 typed_exact inj U _ T x y (rank_wf U n a) tx ty).
  - intro test. exact (down_at_suffices (typed_suffices (tail_suffices (residual_tail test)))).
Qed.

Theorem tail_iff : DefEqInjectivity model <-> tail_test.
Proof.
  split.
  - intro inj. exact (residual_tail (proj1 typed_residual_iff inj)).
  - intro test. exact (down_at_suffices (typed_suffices (tail_suffices test))).
Qed.

Print Assumptions screen.
Print Assumptions upper_tail.
Print Assumptions residual_tail.
Print Assumptions tail_suffices.
Print Assumptions typed_residual_iff.
Print Assumptions tail_iff.
