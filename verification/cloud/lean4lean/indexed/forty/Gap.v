(** Six more calls permit at most a factor nine plus a small
    additive term. This counts precisely the rows in (a,b]. *)
From Stdlib Require Import List Bool Arith Lia.
From Joint Require Import ComposeData.
From Forty Require Import Slice.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition bound a i :=
  match i with
  | 0=>a | 1=>a+1 | 2=>2*a+1 | 3=>3*a+1 | 4=>4*a+3 | 5=>6*a+4 | _=>9*a+4
  end.

Lemma base a i : a<=bound a i.
Proof. destruct i as [|[|[|[|[|[|i]]]]]];cbn [bound];lia. Qed.

Lemma step a i k : 10<=a -> i<=6 -> k<=i -> S (k*bound a (i-k))<=bound a i.
Proof.
  intros pos small fit.
  destruct i as [|[|[|[|[|[|[|i]]]]]]];[| | | | | | |lia];
    destruct k as [|[|[|[|[|[|[|k]]]]]]];try lia;
    cbn [Nat.sub bound];lia.
Qed.

Lemma charge ss w a p : (forall d,In d ss -> d<=a -> d<=p) ->
  pay ss w<=a -> pay ss w<=length w*p.
Proof.
  intros all. induction w as [|j w ih];[reflexivity|]. cbn [pay length].
  intro cap. assert (top:nth j ss 0<=p).
  { destruct (lt_dec j (length ss)) as [lt|ge].
    - apply all;[now apply nth_In|lia].
    - rewrite nth_overflow by lia. lia. }
  rewrite Nat.mul_succ_l. specialize (ih ltac:(lia)). lia.
Qed.

Theorem growth gs a b : 10<=a -> a<=b ->
  forall i,i<=6 -> bill gs b<=bill gs a+i ->
  forall d,In d (scores gs) -> d<=b -> d<=bound a i.
Proof.
  intros pos le. induction gs as [|w gs ih];[intros i small room d;contradiction|].
  cbn [bill scores]. intros i small room d hit cap.
  assert (older:bill gs b<=bill gs a+i).
  { destruct (Nat.leb_spec (S (pay (scores gs) w)) b),
             (Nat.leb_spec (S (pay (scores gs) w)) a);lia. }
  apply in_app_iff in hit as [mem|[eq|[]]];[exact (ih i small older d mem cap)|].
  subst d. destruct (le_dec (S (pay (scores gs) w)) a) as [low|high].
  - exact (Nat.le_trans _ _ _ low (base a i)).
  - rewrite (proj2 (Nat.leb_le _ _) cap),(proj2 (Nat.leb_gt (S (pay (scores gs) w)) a) ltac:(lia)) in room.
    pose proof (@Slice.mono gs a b le).
    assert (left:bill gs b<=bill gs a+(i-length w)) by lia.
    pose proof (@charge (scores gs) w b (bound a (i-length w)) (ih (i-length w) ltac:(lia) left) ltac:(lia)) as price.
    eapply Nat.le_trans;[apply le_n_S;exact price|apply step;lia].
Qed.

Theorem gap gs a b : 10<=a -> 9*a+4<b -> In b (scores gs) -> bill gs a+7<=bill gs b.
Proof.
  intros pos big hit. destruct (le_dec (bill gs b) (bill gs a+6)) as [le|n];[|lia].
  pose proof (@growth gs a b pos ltac:(lia) 6 ltac:(lia) le b hit (Nat.le_refl _)) as small.
  cbn [bound] in small. lia.
Qed.

Print Assumptions base.
Print Assumptions step.
Print Assumptions charge.
Print Assumptions growth.
Print Assumptions gap.
