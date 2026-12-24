(** Realize every degree from MixedOrder with actual declarative
    histories. The numerical limit uses the indexed block. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping EnvDeclTheory.
From Joint Require Import StratClosed GenericRank Spectrum Unbounded Universal
  Conservative MixedOrder PropSelectors PromotionErase LimitDecl LimitHistory
  LimitErase LimitSpectrum.
From Joint Require HiddenPure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma below_limit d F : represents d F -> d <> Numerical ->
  (PureInclusion F E <-> below d Numerical).
Proof.
  intros rep notlim.
  destruct rep as [|s U v F w add ok|U v F w add bad|n F add| |F add].
  - split; [intro;exact I|intro;exact (empty_inclusion wf)].
  - split; [intro;exact I|intro;exact (single_inclusion w add ok wf)].
  - rewrite (HiddenPure.pure_test w add wf). split; [intro;exact I|].
    intros _ _. exact (first_rank_selects wf (every_number 1)).
  - rewrite (pure_test (strat_numeral_wf (S n)) add wf).
    split; [intro;exact I|intro;exact (every_number (S n))].
  - contradiction.
  - rewrite (@pure_test F E 1 (VLParam 0) (le_n 1) add wf).
    exact (conj limit_symbolic_fails (fun h => False_rect _ h)).
Qed.

Lemma above_limit d F : represents d F -> d <> Numerical ->
  (PureInclusion E F <-> below Numerical d).
Proof.
  intros rep notlim. destruct (fixed_rank rep) as [_ [num top]].
  split.
  - intro sub.
    assert (all : forall n, below (Finite n) d).
    { intro n. exact (proj1 (num n) (pure_numbers wf sub (every_number (S n)))). }
    destruct d; cbn [below] in *; try contradiction; try exact (all 0).
    specialize (all (S n)). lia.
  - intro le. assert (full : below Total d) by (destruct d; cbn [below] in *; tauto).
    intros W G x y T g hx hy ht eq.
    exact (@promote_in_full F (ranked_wf rep) (proj2 top full)
      W G x y T g hx hy ht (@limit_pure W G x y T g hx hy ht eq)).
Qed.

Definition stage d F :=
  match d with
  | Numerical => F = E
  | _ => represents d F
  end.

Lemma degree_eq_dec (d e:degree) : {d=e}+{d<>e}.
Proof. decide equality. apply Nat.eq_dec. Qed.

Lemma off_limit d F : d <> Numerical -> (stage d F <-> represents d F).
Proof. destruct d; cbn; tauto. Qed.

Theorem all_histories d : exists F, stage d F /\ VEnvTraceWF F.
Proof.
  destruct (degree_eq_dec d Numerical) as [->|other].
  - exists E. split; [reflexivity|eexists;exact history].
  - destruct (realized d) as [F [rep tr]]. exists F.
    exact (conj (proj2 (off_limit F other) rep) (tr other)).
Qed.

Theorem history_order d e F G : stage d F -> stage e G ->
  (PureInclusion F G <-> below d e).
Proof.
  destruct (degree_eq_dec d Numerical) as [->|l],
           (degree_eq_dec e Numerical) as [->|r].
  - cbn [stage below]. intros -> ->. split; [intro;exact I|intros _ W D x y T _ _ _ _ h;exact h].
  - rewrite (off_limit G r). cbn [stage]. intros -> rep. exact (above_limit rep r).
  - rewrite (off_limit F l). cbn [stage]. intros rep ->. exact (below_limit rep l).
  - rewrite (off_limit F l), (off_limit G r). apply mixed_order.
Qed.

Print Assumptions below_limit.
Print Assumptions above_limit.
Print Assumptions degree_eq_dec.
Print Assumptions off_limit.
Print Assumptions all_histories.
Print Assumptions history_order.
