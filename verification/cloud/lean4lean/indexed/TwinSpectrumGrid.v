(** To separate two level expressions, assignments up to two plus
    their maximum successor depth suffice. The bound is independent
    of the original counterexample's values, including under imax. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition lower k x := match x with 0 => 0 | S n => S (n - k) end.

Definition bounds k d a b :=
  (a = 0 <-> b = 0) /\ a <= b + k /\ b <= Nat.max (S d) (a - k).

Lemma join k d e a b p q : bounds k d a b -> bounds k e p q ->
  bounds k (Nat.max d e) (Nat.max a p) (Nat.max b q).
Proof.
  unfold bounds. intros [zero [lo hi]] [zero' [lo' hi']].
  split;[clear lo hi lo' hi';lia|].
  split;[clear hi hi';lia|].
  apply Nat.max_lub.
  - eapply Nat.le_trans;[exact hi|]. apply Nat.max_le_compat;lia.
  - eapply Nat.le_trans;[exact hi'|]. apply Nat.max_le_compat;lia.
Qed.

Lemma lowered k xs e :
  let a := vlevel_eval xs e in let b := vlevel_eval (map (lower k) xs) e in
  (a = 0 <-> b = 0) /\ a <= b + k /\ b <= Nat.max (S (depth e)) (a - k).
Proof.
  change (bounds k (depth e) (vlevel_eval xs e) (vlevel_eval (map (lower k) xs) e)).
  induction e as [|e ih|e ih v jh|e ih v jh|i]; cbn [depth vlevel_eval].
  - unfold bounds;lia.
  - unfold bounds in *. lia.
  - exact (join ih jh).
  - unfold vlevel_imax_nat.
    destruct (vlevel_eval (map _ _) v) eqn:a,(vlevel_eval xs v) eqn:b.
    + unfold bounds;lia.
    + unfold bounds in jh;lia.
    + unfold bounds in jh;lia.
    + exact (join ih jh).
  - rewrite map_zero by reflexivity. unfold bounds,lower. destruct (nth i xs 0);lia.
Qed.

Lemma separates U d u v xs :
  vlevel_wf U u -> vlevel_wf U v -> depth u <= d ->
  vlevel_eval xs u < vlevel_eval xs v ->
  exists ys, In ys (grid U (S (S d))) /\ vlevel_eval ys u < vlevel_eval ys v.
Proof.
  intros wu wv cap lt.
  set (k := vlevel_eval xs u - S d).
  set (zs := map (lower k) xs).
  pose proof (lowered k xs u) as a. pose proof (lowered k xs v) as b.
  cbv zeta in a,b. fold zs in a,b.
  assert (cut : vlevel_eval zs u <= S d /\ vlevel_eval zs u < vlevel_eval zs v).
  { destruct a as [_ [_ upper]], b as [_ [below _]].
    assert (eq : k = vlevel_eval xs u - S d) by reflexivity.
    destruct k as [|k].
    - assert (same : zs = xs).
      { unfold zs. clear -xs. induction xs as [|[|x] xs ih];cbn;now rewrite ?ih,?Nat.sub_0_r. }
      rewrite same. lia.
    - lia. }
  assert (size : Forall (fun z => z <= S (S d)) (map (clip (S d)) zs)).
  { apply Forall_forall. intros z mem. apply in_map_iff in mem as [x [<- _]]. unfold clip. lia. }
  destruct (on_grid U size) as [ys [mem e]].
  exists ys. split;[exact mem|]. rewrite (same_eval e wu),(same_eval e wv).
  pose proof (clipped (S d) zs u). pose proof (clipped (S d) zs v).
  unfold clip in *. lia.
Qed.

Definition same U u v := forallb (fun xs => vlevel_eval xs u =? vlevel_eval xs v)
  (grid U (S (S (Nat.max (depth u) (depth v))))).

Theorem same_exact U u v : vlevel_wf U u -> vlevel_wf U v ->
  (same U u v = true <-> vlevel_equiv u v).
Proof.
  intros wu wv. unfold same. rewrite forallb_forall. split.
  - intros h xs. destruct (Nat.lt_trichotomy (vlevel_eval xs u) (vlevel_eval xs v))
      as [p|[eq|p]]; [|exact eq|].
    + destruct (separates wu wv (Nat.le_max_l _ (depth v)) p) as [ys [m l]].
      specialize (h ys m). apply Nat.eqb_eq in h. lia.
    + destruct (separates wv wu (Nat.le_max_r (depth u) _) p) as [ys [m l]].
      specialize (h ys m). apply Nat.eqb_eq in h. lia.
  - intros eq xs _. apply Nat.eqb_eq. exact (eq xs).
Qed.

Fixpoint scoped U e :=
  match e with
  | VLZero => true
  | VLParam i => i <? U
  | VLSucc v => scoped U v
  | VLMax u v | VLIMax u v => scoped U u && scoped U v
  end.

Lemma scoped_exact U e : scoped U e = true <-> vlevel_wf U e.
Proof.
  induction e; cbn [scoped vlevel_wf]; try tauto; try apply Nat.ltb_lt;
    now rewrite andb_true_iff,IHe1,IHe2.
Qed.

Print Assumptions join.
Print Assumptions lowered.
Print Assumptions separates.
Print Assumptions same_exact.
Print Assumptions scoped_exact.
