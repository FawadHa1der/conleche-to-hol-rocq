(** Cuts give upper bounds on numerical tests. The eventual model
    separates a free parameter even if there is no finite cut. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded StratClosed
  ConstantGraph PromoteGraph Eventual LimitDecl LimitTelescope LimitDependent
  FibreLevel FibreSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition cut b u := U b (vlevel_eval [] u).

Lemma cut_ext b u t : vlevel_equiv u t -> cut b u = cut b t.
Proof. intro e. unfold cut. now rewrite e. Qed.

Lemma cut_sem b : Graph.Hierarchy (cut b).
Proof.
  constructor.
  - intro u. apply u_sort.
  - intros u t e. rewrite (cut_ext b e). apply eqv_refl.
  - intros u t A B. exact (@u_pi b (vlevel_eval [] u) (vlevel_eval [] t) A B).
  - intros A x y. exact (@u_thin b 0 A x y (Nat.le_0_l b)).
Qed.

Lemma observes_cut b i : b < i -> D (U b i) (ty atom).
Proof.
  intro h. right. split; [exact h|].
  destruct (i-b) eqn:e; [lia|constructor; constructor].
Qed.

Lemma cut_tracks b v : vlevel_eval [b] v <= b -> tracks (cut b) v.
Proof.
  intros bound u. destruct (Nat.lt_ge_cases b (vlevel_eval [] u)) as [gt|le].
  - left. exact (observes_cut gt).
  - right. unfold Graph.thin, cut. rewrite vlevel_inst_eval. cbn [map].
    intros A x y. apply u_thin.
    exact (Nat.le_trans _ _ _ (unary_mono v le) bound).
Qed.

Theorem upper_bound v k b : vlevel_eval [b] v <= b -> at_number (env v) k -> k <= b.
Proof.
  intros cap eq. destruct (Nat.lt_ge_cases b k) as [gt|le]; [|exact le].
  exfalso. refine (@separate (cut b) v (cut_sem b) (cut_ext b)
    (cut_tracks cap) 0 (strat_numeral k) _ eq).
  unfold cut. rewrite strat_numeral_eval. exact (observes_cut gt).
Qed.

Lemma eventual_ext u t : vlevel_equiv u t -> Eventual.L u = Eventual.L t.
Proof. intro e. unfold Eventual.L. now rewrite (classify_eq e). Qed.

Lemma eventual_tracks v : vlevel_wf 1 v -> tracks Eventual.L v.
Proof.
  intros w u. destruct (shared_level u w) as [[a b]|[k a]].
  - right. unfold Graph.thin. rewrite b. intros A x y. apply u_thin. lia.
  - left. rewrite a. apply high_input.
Qed.

Theorem no_symbolic v : vlevel_wf 1 v -> ~ equal_selectors (env v) 1 a.
Proof.
  intro w. exact (@separate Eventual.L v hierarchy eventual_ext (eventual_tracks w)
    1 a (high_input 0)).
Qed.

Theorem no_total v : vlevel_wf 1 v -> ~ collapsed (env v).
Proof.
  intros w all. apply (no_symbolic w).
  exact (proj2 (@selector_spectrum (env v) 1 a
    (VEnvDeclsWF_to_VEnvWF (history w)) (le_n 1)) all).
Qed.

Print Assumptions cut_ext.
Print Assumptions cut_sem.
Print Assumptions observes_cut.
Print Assumptions cut_tracks.
Print Assumptions upper_bound.
Print Assumptions eventual_ext.
Print Assumptions eventual_tracks.
Print Assumptions no_symbolic.
Print Assumptions no_total.
