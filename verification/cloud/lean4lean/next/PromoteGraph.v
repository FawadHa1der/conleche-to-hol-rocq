(** The two projections have incomparable graph values at every
    infinite height in the proposed rank assignment. Positive finite
    observations suffice to define a continuous promotion operation. *)
From Joint Require Import MarkedEval.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition T (S : Val) := pi S (fun A => pi A (fun _ => pi A (fun _ => A))).
Definition P (S : Val) := lam S (fun A => lam A (fun x => lam A (fun _ => x))).
Definition Q (S : Val) := lam S (fun A => lam A (fun _ => lam A (fun y => y))).

Lemma regular_index k : regular (fun s => s k).
Proof.
  split.
  - intros s t h. apply h.
  - intros J p s h t. apply t.
Qed.

Local Abbreviation env0 := (fun (_ : nat) (_ : token) => False).
Local Abbreviation bind := (regular_bind (@lam_mono) (@lam_sup)).

Lemma P_el S : El (T S) (P S).
Proof.
  unfold T, P. apply lam_el.
  - exact (@regular_cont _ env0
      (bind (regular_index 0) (bind (regular_index 1) (regular_index 1)))).
  - intros A a. apply lam_el.
    + exact (@regular_cont _ (push env0 A)
        (bind (regular_index 1) (regular_index 1))).
    + intros x hx. apply lam_el.
      * exact (@regular_cont _ (push (push env0 A) x) (regular_index 1)).
      * intros _ _. exact hx.
Qed.

Lemma Q_el S : El (T S) (Q S).
Proof.
  unfold T, Q. apply lam_el.
  - exact (@regular_cont _ env0
      (bind (regular_index 0) (bind (regular_index 1) (regular_index 0)))).
  - intros A a. apply lam_el.
    + exact (@regular_cont _ (push env0 A)
        (bind (regular_index 1) (regular_index 0))).
    + intros x hx. apply lam_el.
      * exact (@regular_cont _ (push (push env0 A) x) (regular_index 0)).
      * intros y hy. exact hy.
Qed.

Definition tau := arr [ty atom] (arr [atom] (arr [] atom)).
Definition tau' := arr [ty atom] (arr [] (arr [atom] atom)).

Definition b (S' X : Val) : Val := fun t =>
  (X tau /\ P S' t) \/ (X tau' /\ Q S' t).
Definition K (S S' : Val) := lam (T S) (b S').

Lemma b_cont S' : continuous (b S').
Proof.
  split.
  - intros X Y h t [[x p]|[x q]].
    + left. exact (conj (h _ x) p).
    + right. exact (conj (h _ x) q).
  - intros J p ch t. split.
    + intros [[[i [ai h]] y]|[[i [ai h]] y]]; exists i;
        split; [assumption|left|assumption|right]; auto.
    + intros [i [ai [[h y]|[h y]]]]; [left|right]; split; try assumption; now exists i.
Qed.

Lemma b_el S' X : El (T S') (b S' X).
Proof.
  destruct (P_el S') as [dp up]. destruct (Q_el S') as [dq uq].
  split.
  - intros t [[_ p]|[_ q]]; [exact (dp _ p)|exact (dq _ q)].
  - intros s t [[h p]|[h q]] d r.
    + left. exact (conj h (up _ _ p d r)).
    + right. exact (conj h (uq _ _ q d r)).
Qed.

Lemma K_el S S' : El (pi (T S) (fun _ => T S')) (K S S').
Proof. apply lam_el; [apply b_cont|intros; apply b_el]. Qed.

(** Only one universe token is needed for both observations. *)
Lemma single_input A t : D A t -> finite_in [t] (D A).
Proof. intros h s [<-|[]]. exact h. Qed.

Lemma single_point A t : D A t -> C A [t] t.
Proof.
  intro d. exact (conj d (ex_intro _ t (conj (or_introl eq_refl) (below_refl t)))).
Qed.

Lemma observes S : D S (ty atom) ->
  P S tau /\ Q S tau'.
Proof.
  intro d. pose proof (single_input d) as one.
  assert (a : D (C S [ty atom]) atom) by exact (single_point d).
  pose proof (single_input a) as two.
  assert (emp : finite_in [] (D (C S [ty atom]))) by (intros t h; contradiction).
  exact (conj (conj one (conj two (conj emp (single_point a))))
              (conj one (conj emp (conj two (single_point a))))).
Qed.

Lemma excludes S : ~ P S tau' /\ ~ Q S tau.
Proof.
  split; intros [_ [_ [_ [_ [t [bad _]]]]]]; contradiction.
Qed.

Lemma high_input k : D (U 2 (k + 3)) (ty atom).
Proof.
  right. split; [lia|].
  replace (k + 3 - 2) with (Datatypes.S k) by lia.
  constructor. constructor.
Qed.

Theorem PQ_apart k : ~ eqv (P (U 2 (k + 3))) (Q (U 2 (k + 3))).
Proof.
  intro h. exact (proj2 (excludes _) (proj1 (h tau) (proj1 (observes (high_input k))))).
Qed.

Lemma finite_projections t : ~ P (U 2 0) t /\ ~ Q (U 2 0) t.
Proof.
  split; intro h; destruct t as [|u|F t]; try contradiction;
    destruct h as [_ h]; destruct t as [|v|G t]; try contradiction;
    destruct h as [_ h]; destruct t as [|w|H t]; try contradiction;
    destruct h as [_ [[[[e _]|[e _]] _] _]]; lia.
Qed.

Lemma K_left S S' :
  ((S = U 2 0 /\ S' = U 2 0) \/ exists k, S = U 2 (k + 3)) ->
  eqv (app (K S S') (P S)) (P S').
Proof.
  intro h. eapply eqv_trans; [exact (beta (b_cont S') (P_el S))|].
  intro t. unfold b.
  destruct h as [[-> ->]|[k ->]].
  - destruct (finite_projections t). tauto.
  - destruct (observes (high_input k)). destruct (excludes (U 2 (k + 3))). tauto.
Qed.

Lemma K_right S S' :
  ((S = U 2 0 /\ S' = U 2 0) \/ exists k, S = U 2 (k + 3)) ->
  eqv (app (K S S') (Q S)) (Q S').
Proof.
  intro h. eapply eqv_trans; [exact (beta (b_cont S') (Q_el S))|].
  intro t. unfold b.
  destruct h as [[-> ->]|[k ->]].
  - destruct (finite_projections t). tauto.
  - destruct (observes (high_input k)). destruct (excludes (U 2 (k + 3))). tauto.
Qed.

Print Assumptions P_el.
Print Assumptions Q_el.
Print Assumptions b_cont.
Print Assumptions b_el.
Print Assumptions K_el.
Print Assumptions observes.
Print Assumptions excludes.
Print Assumptions high_input.
Print Assumptions PQ_apart.
Print Assumptions finite_projections.
Print Assumptions K_left.
Print Assumptions K_right.
