(** One constant or one input coordinate attains each level value.
    The same lower bound survives every change preserving zeroes. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition atn (xs:list nat) i := nth i xs 0.
Definition mask U xs ys := forall i, i < U -> (atn xs i = 0 <-> atn ys i = 0).

Lemma reverse U xs ys : mask U xs ys -> mask U ys xs.
Proof. intros a i h. symmetry. apply a,h. Qed.

Lemma chain U xs ys zs : mask U xs ys -> mask U ys zs -> mask U xs zs.
Proof. intros a b i h. rewrite (a _ h). apply b,h. Qed.

Lemma zero U xs ys e : vlevel_wf U e -> mask U xs ys ->
  (vlevel_eval xs e = 0 <-> vlevel_eval ys e = 0).
Proof.
  intros wf same. induction e;cbn [vlevel_eval vlevel_wf] in *;try lia.
  - destruct wf. specialize (IHe1 H). specialize (IHe2 H0). lia.
  - specialize (IHe2 (proj2 wf)). unfold vlevel_imax_nat.
    destruct (vlevel_eval xs e2),(vlevel_eval ys e2);lia.
  - apply same,wf.
Qed.

Definition peak U xs e :=
  let a := vlevel_eval xs e in
  (a <= depth e /\ forall ys, mask U xs ys -> a <= vlevel_eval ys e) \/
  exists i t, i < U /\ 0 < atn xs i /\ t <= depth e /\ a = atn xs i + t /\
    forall ys, mask U xs ys -> atn ys i + t <= vlevel_eval ys e.

Lemma wins U xs e f : peak U xs e ->
  depth e <= depth f -> vlevel_eval xs f = vlevel_eval xs e ->
  (forall ys, mask U xs ys -> vlevel_eval ys e <= vlevel_eval ys f) -> peak U xs f.
Proof.
  unfold peak. intros [[small bound]|(i & t & ok & nz & low & eq & bound)] d hit le.
  - left. split;[lia|]. intros ys m. specialize (le ys m). specialize (bound ys m). lia.
  - right. exists i,t. repeat split;try lia. intros ys m.
    exact (Nat.le_trans _ _ _ (bound ys m) (le ys m)).
Qed.

Theorem winner U xs e : vlevel_wf U e -> peak U xs e.
Proof.
  induction e as [|e ih|e ih v jh|e ih v jh|i];intro wf.
  - left. split;intros;apply Nat.le_0_l.
  - destruct (ih wf) as [[small bound]|(i & t & ok & nz & low & eq & bound)].
    + left. split;[now apply le_n_S|]. intros ys m. now apply le_n_S,bound.
    + right. exists i,(S t). cbn [depth vlevel_eval]. repeat split;try lia.
      intros ys m. specialize (bound ys m). lia.
  - destruct (Nat.le_ge_cases (vlevel_eval xs e) (vlevel_eval xs v)).
    + eapply (wins (jh (proj2 wf)));cbn [depth vlevel_eval];intros;lia.
    + eapply (wins (ih (proj1 wf)));cbn [depth vlevel_eval];intros;lia.
  - destruct (vlevel_eval xs v) as [|k] eqn:p.
    + left. cbn [vlevel_eval]. rewrite p. split;intros;apply Nat.le_0_l.
    + assert (step : forall ys, mask U xs ys ->
        vlevel_eval ys (VLIMax e v) = Nat.max (vlevel_eval ys e) (vlevel_eval ys v)).
      { intros ys m. pose proof (zero (proj2 wf) m) as z.
        cbn [vlevel_eval]. unfold vlevel_imax_nat. destruct (vlevel_eval ys v);[lia|reflexivity]. }
      destruct (Nat.le_ge_cases (vlevel_eval xs e) (S k)).
      * eapply (wins (jh (proj2 wf)));[apply Nat.le_max_r| |].
        -- cbn [vlevel_eval]. rewrite p. unfold vlevel_imax_nat. lia.
        -- intros ys m. rewrite (step ys m). apply Nat.le_max_r.
      * eapply (wins (ih (proj1 wf)));[apply Nat.le_max_l| |].
        -- cbn [vlevel_eval]. rewrite p. unfold vlevel_imax_nat. lia.
        -- intros ys m. rewrite (step ys m). apply Nat.le_max_l.
  - destruct (atn xs i) eqn:a.
    + left. cbn [vlevel_eval]. unfold atn in a. rewrite a. split;intros;apply Nat.le_0_l.
    + right. exists i,0. change (i < U) in wf. unfold atn in *. cbn [vlevel_eval].
      repeat split;intros;lia.
Qed.

Print Assumptions reverse.
Print Assumptions chain.
Print Assumptions zero.
Print Assumptions wins.
Print Assumptions winner.
