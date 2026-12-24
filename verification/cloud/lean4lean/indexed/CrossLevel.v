(** Exact normalization stage for comparison against Prop.  Soundness
    gives one implication.  For the other, every generated constant
    atom has positive height, and all guards fire at the all-ones input. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker UniverseSoundness SemanticModel.
From Joint Require Import StratPositive.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition atom (s:sublevel) := match s with SubConst _ n => 0 < n | _ => True end.
Definition rises (a b:result (list sublevel)) :=
  a = Decline OutOfFuel \/ exists xs, a = Accept xs /\ b = Accept xs /\ Forall atom xs.

Lemma rise_ok xs : Forall atom xs -> rises (Accept xs) (Accept xs).
Proof. intro h. right. now exists xs. Qed.
Lemma rise_pair a b c d : rises a c -> rises b d ->
  rises (combine_levels a b) (combine_levels c d).
Proof.
  intros [-> | (xs & -> & -> & i)]; [now left|].
  intros [-> | (ys & -> & -> & j)]; [now left|].
  apply rise_ok. now apply Forall_app.
Qed.
Lemma constant_good p k : Forall atom (const_atom p k).
Proof. destruct k; cbn; constructor; [apply Nat.lt_0_succ|constructor]. Qed.

Theorem grow n : forall m u p k, n <= m -> level_has_meta u = false ->
  rises (normalize_aux n u p k) (normalize_aux m u p k).
Proof.
  induction n as [|n ih]; intros m u p k le meta; [now left|].
  destruct m as [|m]; [lia|]. apply Nat.succ_le_mono in le.
  destruct u as [|a|a b|a b|z|z]; cbn [level_has_meta] in meta; try discriminate.
  - apply rise_ok, constant_good.
  - cbn [normalize_aux]. apply ih; assumption.
  - apply orb_false_iff in meta as [s t]. cbn [normalize_aux]. apply rise_pair; apply ih; assumption.
  - apply orb_false_iff in meta as [s t].
    destruct b as [|b|b c|b c|j|j]; cbn [level_has_meta] in t; try discriminate.
    + apply rise_ok, constant_good.
    + cbn [normalize_aux]. apply rise_pair; apply ih; assumption.
    + apply orb_false_iff in t as [l r]. cbn [normalize_aux].
      apply rise_pair; apply ih; [assumption|now cbn;rewrite s,l|assumption|now cbn;rewrite s,r].
    + apply orb_false_iff in t as [l r]. cbn [normalize_aux].
      apply rise_pair; apply ih; [assumption|now cbn;rewrite s,r|assumption|now cbn;rewrite l,r].
    + cbn [normalize_aux].
      destruct (ih m a (guard_insert j p) k le s) as [-> | (xs & -> & -> & g)]; [now left|].
      apply rise_ok. apply Forall_app. split; [apply constant_good|constructor;[exact I|auto]].
  - apply rise_ok. apply Forall_app. split; [apply constant_good|constructor;[exact I|auto]].
Qed.

Definition ones (_:name) := 1.
Lemma positive x : atom x -> 0 < sublevel_eval ones x.
Proof.
  destruct x as [p n|p a n]; unfold sublevel_eval;
  assert (on : guard_holds ones p = true)
    by (apply forallb_forall; intros; reflexivity);
  rewrite on; [auto|intros;apply Nat.lt_0_succ].
Qed.

Fixpoint least u n :=
  match n with
  | 0 => 0
  | S k => match normalize_level k u with
           | Accept _ => least u k
           | _ => S k end
  end.
Definition cost u := least u (level_nodes u).

Lemma rise_level u n m : level_has_meta u = false -> n <= m ->
  rises (normalize_level n u) (normalize_level m u).
Proof. intros h l. unfold normalize_level. rewrite h. apply grow; assumption. Qed.

Lemma stable u n m xs : level_has_meta u = false -> n <= m ->
  normalize_level n u = Accept xs -> normalize_level m u = Accept xs /\ Forall atom xs.
Proof.
  intros h le. destruct (rise_level h le) as [-> | (ys & -> & -> & good)]; [discriminate|].
  injection 1 as <-. auto.
Qed.

Lemma least_spec u n : level_has_meta u = false ->
  forall xs, normalize_level n u = Accept xs ->
  0 < least u n /\ least u n <= n /\ forall m,
    normalize_level m u = if least u n <=? m then Accept xs else Decline OutOfFuel.
Proof.
  intro h. induction n as [|n ih]; intros xs norm.
  - unfold normalize_level in norm. now rewrite h in norm.
  - cbn [least]. destruct (rise_level h (Nat.le_succ_diag_r n)) as [no | (ys & yes & z & good)].
    + rewrite no. split; [lia|]. split; [lia|]. intro m. destruct (S n <=? m) eqn:t.
      * apply Nat.leb_le in t. exact (proj1 (stable h t norm)).
      * apply Nat.leb_gt in t. destruct (rise_level h (ltac:(lia) : m <= n))
          as [q | (ys & q & r & g)]; congruence.
    + rewrite yes. rewrite norm in z. injection z as ->.
      destruct (ih _ yes) as [a [b c]]. repeat split; try lia; exact c.
Qed.

Definition zero u := level_eval ones u =? 0.

Theorem cost_exact u : level_has_meta u = false ->
  0 < cost u /\ cost u <= level_nodes u /\ forall n,
  level_equiv n u LZero = if cost u <=? n then Accept (zero u) else Decline OutOfFuel.
Proof.
  intro h. destruct (normalize_level_sufficient_fuel _ u h (Nat.le_refl _)) as [xs yes].
  destruct (@least_spec u _ h _ yes) as [a [b c]]. split; [exact a|]. split; [exact b|].
  intro n. unfold level_equiv, cost. rewrite c. destruct (least u (level_nodes u) <=? n) eqn:t;
    [apply Nat.leb_le in t|reflexivity].
  destruct n as [|n]; [lia|].
  unfold zero. rewrite <- (normalize_level_sound _ ones _ _ yes).
  destruct xs as [|x xs]; [reflexivity|].
  pose proof (proj2 (stable h (Nat.le_refl _) yes)) as d. inversion d as [|? ? pos]; subst.
  assert (nz : (sublevels_eval ones (x::xs) =? 0) = false)
    by (apply Nat.eqb_neq; cbn [sublevels_eval]; pose proof (positive pos); lia).
  rewrite nz. reflexivity.
Qed.

Lemma read_ones ps u : forall v, vlevel_of_level ps u = Some v ->
  level_eval ones u = vlevel_eval (repeat 1 (length ps)) v.
Proof.
  induction u; intros v eq; cbn in eq; try discriminate.
  - now injection eq as <-.
  - destruct (vlevel_of_level ps u) eqn:t; [|discriminate]. injection eq as <-.
    cbn [vlevel_eval level_eval]. now rewrite (IHu _ eq_refl).
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    injection eq as <-. cbn [vlevel_eval level_eval]. now rewrite (IHu1 _ eq_refl),(IHu2 _ eq_refl).
  - destruct (vlevel_of_level ps u1), (vlevel_of_level ps u2); try discriminate.
    injection eq as <-. cbn [vlevel_eval level_eval]. now rewrite (IHu1 _ eq_refl),(IHu2 _ eq_refl).
  - destruct (index_of_name ps n) eqn:t; [|discriminate]. injection eq as <-.
    cbn [vlevel_eval]. symmetry. transitivity (nth n0 (repeat 1 (length ps)) 1); [apply nth_indep; rewrite repeat_length; exact (index_of_name_lt _ _ t)|apply nth_repeat].
Qed.

Theorem zero_exact ps u v : vlevel_of_level ps u = Some v ->
  (zero u = true <-> vlevel_equiv v VLZero).
Proof.
  intro eq. unfold zero. rewrite Nat.eqb_eq, (read_ones eq).
  split; [exact (strat_rank_zero (@vlevel_of_level_wf ps u _ eq))|intro h; apply h].
Qed.

Lemma leq_refl u : level_eqb u u = true.
Proof.
  induction u; cbn; try rewrite IHu1,IHu2; try rewrite name_eqb_refl; auto.
Qed.
Lemma no_meta ps v : check_level ps v = Accept tt -> level_has_meta v = false.
Proof. unfold check_level. now destruct (level_has_meta v). Qed.

Print Assumptions rise_ok.
Print Assumptions rise_pair.
Print Assumptions constant_good.
Print Assumptions grow.
Print Assumptions positive.
Print Assumptions rise_level.
Print Assumptions stable.
Print Assumptions least_spec.
Print Assumptions cost_exact.
Print Assumptions read_ones.
Print Assumptions zero_exact.
Print Assumptions leq_refl.
Print Assumptions no_meta.
