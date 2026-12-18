(** Canonical unary normal form. The procedure is designed as a reference
    translation. It can enumerate factorially many guard lists. For
    direct equality tests the checker in NestDecide avoids enumeration. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import StratDecLevel UniverseBridge NestSupport NestGuards.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint orders (fuel : nat) (indices : list nat) :=
  match fuel with
  | 0 => [[]]
  | S f => [] :: flat_map (fun i =>
      map (cons i) (orders f (remove Nat.eq_dec i indices))) indices
  end.

Lemma orders_incl n xs g : In g (orders n xs) -> incl g xs.
Proof.
  revert xs g. induction n as [|n ih]; intros xs g h.
  - destruct h as [<-|[]]. intros i [].
  - destruct h as [<-|h]; [intros i []|].
    apply in_flat_map in h. destruct h as [i [hi h]].
    apply in_map_iff in h. destruct h as [k [<- hk]].
    intros j [<-|hj]; [exact hi|].
    exact (proj1 (in_remove _ _ _ _ (ih _ _ hk j hj))).
Qed.

Lemma orders_cover n xs g :
  length g <= n -> NoDup g -> incl g xs -> In g (orders n xs).
Proof.
  revert xs g. induction n as [|n ih]; intros xs [|i g] le nd inc; try (left; reflexivity).
  - cbn in le. lia.
  - right. apply in_flat_map. exists i. split; [apply inc; now left|].
    apply in_map. inversion nd; subst. apply ih; [cbn in le; lia|assumption|].
    intros j hj. apply in_in_remove; [intro h; subst; contradiction|].
    apply inc. now right.
Qed.

Definition branches U := orders U (seq 0 U).
Definition seeds U := None :: map (@Some nat) (seq 0 U).
Definition candidates U M :=
  flat_map (fun g => flat_map (fun i =>
    map (fun k => guard g (bump k (base i))) (seq 0 (S M))) (seeds U)) (branches U).

Lemma candidates_valid U M t : In t (candidates U M) -> vlevel_wf U t.
Proof.
  intro h. apply in_flat_map in h. destruct h as [g [hg h]].
  apply in_flat_map in h. destruct h as [i [hi h]].
  apply in_map_iff in h. destruct h as [k [<- _]].
  assert (w : vlevel_wf U (base i)).
  { destruct hi as [<- |hi]; [exact I|].
    apply in_map_iff in hi. destruct hi as [j [<- hj]].
    apply in_seq in hj. exact (proj2 hj). }
  pose proof (@orders_incl _ _ _ hg) as inc. clear hg.
  induction g as [|p g ih].
  - clear inc. induction k; [exact w|exact IHk].
  - split.
    + apply ih. intros j hj. apply inc. now right.
    + apply (proj2 (proj1 (in_seq _ _ _) (inc p (or_introl eq_refl)))).
Qed.

Lemma candidates_cover U M g i k :
  legal U g -> NoDup g -> vlevel_wf U (base i) -> k <= M ->
  In (guard g (bump k (base i))) (candidates U M).
Proof.
  intros lg nd wi le. apply in_flat_map. exists g. split.
  - assert (inc : incl g (seq 0 U)).
    { intros j hj. apply in_seq. split; [lia|exact (lg j hj)]. }
    apply orders_cover; [|exact nd|exact inc].
    pose proof (NoDup_incl_length nd inc) as h. now rewrite length_seq in h.
  - apply in_flat_map. exists i. split.
    + destruct i as [p|]; [right|now left].
      apply in_map. apply in_seq. exact (conj (Nat.le_0_l _) wi).
    + apply in_map_iff. exists k. split; [reflexivity |apply in_seq; lia].
Qed.

Definition dominated (u t : VLevel) := strat_levelb (VLMax t u) u.

Lemma dominated_iff u t : dominated u t = true <-> vlevel_le t u.
Proof.
  unfold dominated. rewrite strat_levelb_iff. split; intros h ls;
    specialize (h ls); cbn [vlevel_eval] in *; lia.
Qed.

Lemma dominated_congr u v t :
  vlevel_equiv u v -> dominated u t = dominated v t.
Proof.
  intro h. assert (same : dominated u t = true <-> dominated v t = true).
  { rewrite !dominated_iff. split; intros d ls.
    - rewrite <- (h ls). apply d.
    - rewrite (h ls). apply d. }
  destruct (dominated u t), (dominated v t); tauto || intuition discriminate.
Qed.

Fixpoint maximum xs :=
  match xs with [] => VLZero | x :: xs => VLMax x (maximum xs) end.

Lemma maximum_ge t xs : In t xs -> vlevel_le t (maximum xs).
Proof.
  induction xs as [|a xs ih]; [contradiction|].
  intros [<-|h] ls; cbn [maximum vlevel_eval]; [apply Nat.le_max_l|].
  eapply Nat.le_trans; [exact (ih h ls)|apply Nat.le_max_r].
Qed.

Lemma maximum_le xs u :
  (forall t, In t xs -> vlevel_le t u) -> vlevel_le (maximum xs) u.
Proof.
  induction xs as [|a xs ih]; intros h ls; [apply Nat.le_0_l|].
  apply Nat.max_lub; [exact (h _ (or_introl eq_refl) ls)|].
  exact (ih (fun t ht => h _ (or_intror ht)) ls).
Qed.

Definition canonical u :=
  maximum (filter (dominated u) (candidates (support u) (ceiling (support u) u))).

Theorem canonical_wf U u : vlevel_wf U u -> vlevel_wf U (canonical u).
Proof.
  intro hu. destruct (support_min u) as [_ [le _]].
  assert (su : support u <= U) by (apply width_iff in hu; lia).
  unfold canonical. generalize (ceiling (support u) u). intro M.
  assert (h : forall xs, (forall t, In t xs -> vlevel_wf U t) -> vlevel_wf U (maximum xs)).
  { induction xs as [|a xs ih]; intro h; [exact I|]. split; [apply h; now left|].
    apply ih. intros t ht. apply h. now right. }
  apply h. intros t ht. apply filter_In in ht.
  exact (vlevel_wf_mono t su (@candidates_valid _ _ _ (proj1 ht))).
Qed.

Theorem canonical_value u : vlevel_equiv (canonical u) u.
Proof.
  apply vlevel_equiv_le_iff. split.
  - apply maximum_le. intros t ht. apply filter_In in ht.
    apply dominated_iff. exact (proj2 ht).
  - intro ls. pose proof (proj1 (support_min u)) as e. unfold enough in e.
    destruct (@guarded_witness (support u) (trim (support u) u) ls (trim_wf _ _))
      as [g [i [k h]]].
    destruct h as [lg [nd [fires [wi [hit le]]]]].
    assert (bound : k <= ceiling (support u) u).
    { unfold ceiling. rewrite <- (e _).
      apply (@offset_bound _ _ ls g i). repeat split; assumption. }
    assert (mem : In (guard g (bump k (base i)))
                  (filter (dominated u) (candidates (support u) (ceiling (support u) u)))).
    { apply filter_In. split.
      - now apply candidates_cover.
      - apply dominated_iff. intro r. rewrite <- (e r). apply le. }
    rewrite <- (e ls), <- hit. eapply Nat.le_trans;
      [exact (guard_lower _ fires)|exact (@maximum_ge _ _ mem ls)].
Qed.

Theorem canonical_exact u v :
  canonical u = canonical v <-> vlevel_equiv u v.
Proof.
  split.
  - intro eq. apply (vlevel_equiv_trans (vlevel_equiv_symm (canonical_value u))).
    rewrite eq. apply canonical_value.
  - intro e. unfold canonical, ceiling. rewrite (support_congr e), (e _).
    f_equal. apply filter_ext. intros x. now apply dominated_congr.
Qed.

Theorem canonical_idempotent u : canonical (canonical u) = canonical u.
Proof. apply canonical_exact, canonical_value. Qed.

Print Assumptions canonical_wf.
Print Assumptions canonical_value.
Print Assumptions canonical_exact.
Print Assumptions canonical_idempotent.
