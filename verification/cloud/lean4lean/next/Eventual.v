(** Interpret all numerical ranks by the empty graph. On levels with
    parameters, take the eventual offset along a common growing
    valuation. Finite bounds on the expression and valuation length
    are part of the proof, not assumptions about level substitution. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SparseGraph SparseUniverse SparseSound MarkedSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive slope : Type := fixed (c:nat) | growing (k:nat).
Definition plus_one a :=
  match a with fixed c => fixed (S c) | growing k => growing (S k) end.
Definition join a b :=
  match a,b with
  | fixed c, fixed d => fixed (Nat.max c d)
  | growing i, growing j => growing (Nat.max i j)
  | growing i, fixed _ => growing i
  | fixed _, growing j => growing j
  end.
Definition conditional a b :=
  match b with fixed 0 => fixed 0 | _ => join a b end.
Fixpoint classify u :=
  match u with
  | VLZero => fixed 0
  | VLSucc v => plus_one (classify v)
  | VLMax u v => join (classify u) (classify v)
  | VLIMax u v => conditional (classify u) (classify v)
  | VLParam _ => growing 0
  end.
Definition value a t := match a with fixed c => c | growing k => k+t end.
Definition limit a := match a with fixed c => c | growing _ => 0 end.

Lemma value_join a b t : limit a <= t -> limit b <= t ->
  value (join a b) t = Nat.max (value a t) (value b t).
Proof. destruct a,b; cbn [join value limit]; intros; lia. Qed.

Lemma value_cond a b t : limit a <= t -> limit b <= t -> 0 < t ->
  value (conditional a b) t = vlevel_imax_nat (value a t) (value b t).
Proof.
  intros l r h. destruct b as [[|d]|k].
  - reflexivity.
  - exact (@value_join a (fixed (S d)) t l r).
  - change (value (join a (growing k)) t = vlevel_imax_nat (value a t) (k+t)).
    rewrite value_join by assumption.
    cbn [value]. destruct (k+t) eqn:e; [lia|reflexivity].
Qed.

Theorem eventually u : exists N, forall W t, N <= W -> N <= t ->
  vlevel_eval (repeat t W) u = value (classify u) t.
Proof.
  induction u as [|u [b h]|a [b h] c [d j]|a [b h] c [d j]|i].
  - exists 0. reflexivity.
  - exists b. intros W t w l. cbn [classify vlevel_eval]. rewrite h by assumption.
    destruct (classify u); reflexivity.
  - exists (b+d+limit (classify a)+limit (classify c)).
    intros W t w l. cbn [classify vlevel_eval]. rewrite h, j by lia.
    symmetry. apply value_join; lia.
  - exists (S (b+d+limit (classify a)+limit (classify c))).
    intros W t w l. cbn [classify vlevel_eval]. rewrite h, j by lia.
    symmetry. apply value_cond; lia.
  - exists (S i). intros W t w l. cbn [classify vlevel_eval].
    rewrite nth_repeat_lt by lia. reflexivity.
Qed.

Theorem classify_eq u v : vlevel_equiv u v -> classify u = classify v.
Proof.
  intros e. destruct (eventually u) as [b h]. destruct (eventually v) as [d j].
  set (t := S (b+d+limit (classify u)+limit (classify v))).
  pose proof (e (repeat t t)) as r. rewrite h, j in r by (unfold t; lia).
  unfold t in r. destruct (classify u), (classify v); cbn [limit value] in r;
    try f_equal; lia.
Qed.

Definition rank a := match a with fixed _ => 0 | growing k => k+3 end.
Definition L u := U 2 (rank (classify u)).

Lemma next_step u :
  (L u = U 2 0 /\ L (VLSucc u) = U 2 0) \/ exists k, L u = U 2 (k+3).
Proof.
  unfold L. cbn [classify]. destruct (classify u) as [c|k].
  - left. now split.
  - right. now exists k.
Qed.

Lemma formation a b A B : El (U 2 (rank a)) A ->
  (forall x, El A x -> El (U 2 (rank b)) (B x)) ->
  El (U 2 (rank (conditional a b))) (pi A B).
Proof.
  intros x f. destruct b as [c|k].
  - assert (empty:forall t, ~ pi A B t).
    { intros [|[|s|F t]|F t] h; try contradiction.
      destruct (room_value (f _ (C_el A F)) (proj2 h)) as [bad _].
      cbn in bad. lia. }
    split; [intros t h; contradiction (empty t)|intros t z h; contradiction (empty t)].
  - replace (rank (conditional a (growing k))) with
        (vlevel_imax_nat (rank a) (rank (growing k))).
    + exact (u_pi x f).
    + assert (p : forall i, vlevel_imax_nat i (k+3) = Nat.max i (k+3)).
      { intros i. unfold vlevel_imax_nat. destruct (k+3) eqn:z; [lia|reflexivity]. }
      destruct a; cbn [conditional join rank]; rewrite p; lia.
Qed.

Theorem hierarchy : Graph.Hierarchy L.
Proof.
  constructor.
  - intro u. unfold L. cbn [classify]. destruct (classify u) as [c|k].
    + split; [intros [|t|F t] h; cbn in h; try contradiction; lia|
        intros [|s|F s] t h; cbn in h; try contradiction; lia].
    + exact (u_sort 2 (k+3)).
  - intros u v h. unfold L. rewrite (classify_eq h). exact (eqv_refl _).
  - intros u v A B. exact (@formation (classify u) (classify v) A B).
  - intros A x y a b c. exact (@u_thin 2 0 A x y ltac:(lia) a b c).
Qed.

Print Assumptions value_join.
Print Assumptions value_cond.
Print Assumptions eventually.
Print Assumptions classify_eq.
Print Assumptions next_step.
Print Assumptions formation.
Print Assumptions hierarchy.
