(** The optimal coordinate bound for escaping depends on arity.
    At one variable, a single valuation suffices. From two variables
    on, the cap in SharedLevel is sharp at every pair of depths. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import Unbounded SharedLevel AffineBox.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma at_zero e : vlevel_eval [0] e <= depth e.
Proof.
  induction e; cbn [vlevel_eval depth]; try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval [0] e2);lia.
  - destruct n as [|[|n]]; apply le_n.
Qed.

Definition fixed e := exists c, c <= depth e /\
  forall x, 0 < x -> vlevel_eval [x] e = c.
Definition grows e := forall x, 0 < x -> x <= vlevel_eval [x] e.

Lemma unary_form e : vlevel_wf 1 e -> fixed e \/ grows e.
Proof.
  induction e as [|e ih|e ih f jh|e ih f jh|i];intro w.
  - left. exists 0. split; [apply le_n|reflexivity].
  - destruct (ih w) as [[c [le h]]|h].
    + left. exists (S c). cbn [depth vlevel_eval]. split;[lia|intros;now rewrite h].
    + right. intros x p. specialize (h x p). cbn [vlevel_eval]. lia.
  - destruct (ih (proj1 w)) as [[a [l h]]|h], (jh (proj2 w)) as [[b [k q]]|q].
    + left. exists (Nat.max a b). cbn [depth vlevel_eval]. split;[lia|intros;now rewrite h,q].
    + right. intros x p. cbn [vlevel_eval]. specialize (q x p). lia.
    + right. intros x p. cbn [vlevel_eval]. specialize (h x p). lia.
    + right. intros x p. cbn [vlevel_eval]. specialize (h x p). lia.
  - destruct (jh (proj2 w)) as [[b [k q]]|q].
    + destruct b.
      * left. exists 0. split;[lia|intros;cbn [vlevel_eval];now rewrite q].
      * destruct (ih (proj1 w)) as [[a [l h]]|h].
        -- left. exists (Nat.max a (S b)). cbn [depth vlevel_eval]. split;[lia|].
           intros;now rewrite h,q.
        -- right. intros x p. cbn [vlevel_eval]. rewrite q by assumption.
           specialize (h x p). unfold vlevel_imax_nat. lia.
    + right. intros x p. specialize (q x p). cbn [vlevel_eval].
      unfold vlevel_imax_nat. destruct (vlevel_eval [x] f);lia.
  - right. cbn [vlevel_wf] in w. replace i with 0 by lia. intros x p. apply le_n.
Qed.

Lemma upper e x : vlevel_eval [x] e <= x + depth e.
Proof.
  induction e;cbn [vlevel_eval depth];try lia.
  - unfold vlevel_imax_nat. destruct (vlevel_eval [x] e2);lia.
  - destruct n as [|[|n]];cbn;lia.
Qed.

Theorem single u v : vlevel_wf 1 u -> vlevel_wf 1 v ->
  ((exists xs, gap u v xs) <-> gap u v [S (depth u + depth v)]).
Proof.
  intros wu wv. split;[|intro h;eauto].
  intros [xs h]. unfold gap in *.
  set (x := nth 0 xs 0).
  assert (eq : forall i, i < 1 -> nth i [x] 0 = nth i xs 0)
    by (intros [|i] l;[reflexivity|lia]).
  rewrite <- (same_eval eq wu), <- (same_eval eq wv) in h.
  assert (p : x > 0).
  { destruct x; [pose proof (at_zero v);lia|lia]. }
  destruct (unary_form wu) as [[a [l r]]|r].
  2: { specialize (r x p). pose proof (upper v x). lia. }
  destruct (unary_form wv) as [[b [k q]]|q].
  - rewrite q in h by assumption. lia.
  - rewrite r by lia. specialize (q (S (depth u + depth v)) ltac:(lia)). lia.
Qed.

Definition sufficient d i j b :=
  forall u v, vlevel_wf d u -> vlevel_wf d v -> depth u = i -> depth v = j ->
    (exists xs, gap u v xs) ->
    exists ys, length ys = d /\ Forall (fun x => x <= b) ys /\ gap u v ys.

Definition bound d i j :=
  match d with 0 => 0 | 1 => S (i+j) | _ => S (S (i+j)) end.

Lemma enough d i j b : bound d i j <= b -> sufficient d i j b.
Proof.
  intros le u v wu wv <- <- [xs h]. destruct d as [|[|d]];cbn [bound] in le.
  - assert (eq : forall i, i < 0 -> nth i [0] 0 = nth i xs 0) by lia.
    unfold gap in h. rewrite <- (same_eval eq wv) in h. pose proof (at_zero v). lia.
  - exists [S (depth u + depth v)]. split; [reflexivity|]. split; [now constructor|].
    apply (single wu wv). eauto.
  - destruct (gap_corner wv h) as [ys [m q]].
    destruct (candidate_bound m) as [len c]. exists ys. split; [exact len|].
    split; [|exact q]. apply Forall_forall. intros x t. apply Forall_forall with (x:=x) in c;
      [unfold jump in c;lia|exact t].
Qed.

Lemma add_depth i x : depth (plus_level i x) = i + depth x.
Proof. induction i;cbn;congruence. Qed.

Lemma single_lower i j b : sufficient 1 i j b -> S (i+j) <= b.
Proof.
  intro cover.
  set (u := plus_level i VLZero).
  set (v := VLMax (plus_level j VLZero) (VLParam 0)).
  assert (a : depth u = i) by (unfold u;rewrite add_depth;cbn;lia).
  assert (c : depth v = j) by (unfold v;cbn [depth];rewrite add_depth;cbn;lia).
  assert (g : gap u v [S (i+j)]).
  { unfold gap. rewrite c. unfold u,v. cbn [vlevel_eval]. rewrite !plus_eval. cbn. lia. }
  assert (wu : vlevel_wf 1 u) by (apply plus_wf;exact I).
  assert (wv : vlevel_wf 1 v) by (split;[apply plus_wf;exact I|exact (le_n 1)]).
  destruct (cover u v wu wv a c (ex_intro _ _ g))
    as [[|x xs] [len [ok h]]];[discriminate|].
  inversion ok; unfold gap in h. rewrite c in h. unfold u,v in h.
  cbn [vlevel_eval] in h. rewrite !plus_eval in h. cbn in h. lia.
Qed.

Lemma pair_lower d i j b : sufficient (S (S d)) i j b -> S (S (i+j)) <= b.
Proof.
  intro cover.
  set (u := plus_level i (VLParam 1)).
  set (v := VLMax (plus_level j VLZero) (VLIMax (VLParam 0) (VLParam 1))).
  assert (a : depth u = i) by (unfold u;rewrite add_depth;cbn;lia).
  assert (c : depth v = j) by (unfold v;cbn [depth];rewrite add_depth;cbn;lia).
  assert (g : gap u v [S (S (i+j));1]).
  { unfold gap. rewrite c. unfold u,v. cbn [vlevel_eval]. rewrite !plus_eval. cbn. lia. }
  assert (wu : vlevel_wf (S (S d)) u) by (apply plus_wf;cbn;lia).
  assert (wv : vlevel_wf (S (S d)) v) by (split;[apply plus_wf;exact I|cbn;lia]).
  destruct (cover u v wu wv a c (ex_intro _ _ g))
    as [[|x [|y xs]] [len [ok h]]];try discriminate.
  inversion ok; unfold gap in h. rewrite c in h. unfold u,v in h.
  cbn [vlevel_eval] in h. rewrite !plus_eval in h. cbn in h.
  destruct y;cbn in h;lia.
Qed.

Theorem optimal d i j b : sufficient d i j b <-> bound d i j <= b.
Proof.
  split;[|apply enough]. destruct d as [|[|d]];cbn [bound].
  - intros;lia.
  - apply single_lower.
  - apply (pair_lower (d:=d)).
Qed.

Print Assumptions at_zero.
Print Assumptions unary_form.
Print Assumptions upper.
Print Assumptions single.
Print Assumptions enough.
Print Assumptions add_depth.
Print Assumptions single_lower.
Print Assumptions pair_lower.
Print Assumptions optimal.
