(** Absolute and relative cost of losing adaptivity. The absolute
    difference more than doubles at each extra outside slot, but
    the largest ratio is attained at the small instance (1,4). *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import WindowCount MenuCount.
From Joint Require WindowExact WindowExactCount MarkerSplit RangeTotal.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition saving h k := h+1+(2^k-2)*(2^(h+1)+2*h+k-1).

Lemma adaptive h k D : 0<h -> width h k<D ->
  RangeTotal.cost h k D=MarkerSplit.charge h k+2.
Proof.
  intros pos deep. unfold RangeTotal.cost.
  rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),(proj2 (Nat.leb_gt D _) deep).
  reflexivity.
Qed.

Theorem difference h k D : 0<h -> S (S (width h k))<=D ->
  price h k=RangeTotal.cost h k D+saving h k.
Proof.
  intros pos deep. rewrite adaptive by lia. unfold price,saving. lia.
Qed.

Lemma growth h k : 0<k -> 2*saving h k < saving h (S k).
Proof.
  intro live. assert (base:2<=2^k) by
    (change (2^1<=2^k);apply Nat.pow_le_mono_r;lia).
  unfold saving.
  replace (2^S k-2) with (2*(2^k-2)+2) by (rewrite Nat.pow_succ_r by lia;lia).
  nia.
Qed.

Lemma multiple h k D : 2<=h -> 2<=k -> width h k<D ->
  saving h k < RangeTotal.cost h k D.
Proof.
  intros mh mk deep. rewrite adaptive by lia.
  assert (a:4<=2^h) by (change (2^2<=2^h);apply Nat.pow_le_mono_r;lia).
  assert (b:4<=2^k) by (change (2^2<=2^k);apply Nat.pow_le_mono_r;lia).
  assert (c:2<=2^(h-1)) by (change (2^1<=2^(h-1));apply Nat.pow_le_mono_r;lia).
  set (x:=2^h-1). set (y:=2^k-1).
  assert (rate:2^(h+1)+2*h+k-1<=x+h*(x-1)+k*x).
  { rewrite Nat.pow_add_r. change (2^1) with 2.
    assert (3<=x) by (unfold x;lia). unfold x in *. nia. }
  assert (bill:(2^k-2)*(2^(h+1)+2*h+k-1)<=y*(x+h*(x-1)+k*x)).
  { apply Nat.mul_le_mono;[unfold y;lia|exact rate]. }
  unfold MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices,saving.
  fold x y. nia.
Qed.

Lemma one k D : 2<=k -> width 1 k<D ->
  RangeTotal.cost 1 k D=(k+1)*2^k+1 /\
  price 1 k+2*k+7=(2*k+6)*2^k.
Proof.
  intros mk deep. rewrite adaptive by lia.
  assert (b:4<=2^k) by (change (2^2<=2^k);apply Nat.pow_le_mono_r;lia).
  unfold price,MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices.
  change (2^1-1) with 1. change (1*2^(1-1)-1) with 0.
  change (2^(1+1)) with 4. split;nia.
Qed.

Theorem crossover h k D : 0<h -> 2<=k -> S (S (width h k))<=D ->
  (if h=?1 then 2*RangeTotal.cost h k D < price h k
   else price h k < 2*RangeTotal.cost h k D).
Proof.
  intros pos mk deep. destruct (Nat.eqb_spec h 1) as [->|ne].
  - destruct (@one k D mk ltac:(lia)) as [a b].
    assert (k+2<=2^k).
    { clear -mk. induction mk;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
    nia.
  - rewrite (@difference h k D pos deep). pose proof (@multiple h k D ltac:(lia) mk ltac:(lia)). lia.
Qed.

Theorem sharp h k D : 0<h -> 2<=k -> S (S (width h k))<=D ->
  81*price h k<=209*RangeTotal.cost h k D /\
  (81*price h k=209*RangeTotal.cost h k D <-> h=1 /\ k=4).
Proof.
  intros pos mk deep. destruct (Nat.eq_dec h 1) as [->|ne].
  - destruct (@one k D mk ltac:(lia)) as [a b].
    destruct (le_dec 6 k) as [big|small].
    + assert (277*2^k<=47*k*2^k) by (apply Nat.mul_le_mono_r;lia).
      split;[nia|split;[nia|intros [_ eq];lia]].
    + assert (k=2 \/ k=3 \/ k=4 \/ k=5) by lia.
      destruct H as [->|[->|[->| ->]]];cbn [Nat.pow] in a,b; (split;[lia|split;lia]).
  - pose proof (@crossover h k D pos mk deep) as bound.
    rewrite (proj2 (Nat.eqb_neq _ _) ne) in bound. split;[lia|split;[lia|tauto]].
Qed.

(** The large-k ratio has a uniform error bound. Multiply through
    by the adaptive count and x = 2^h - 1 to avoid division. The
    leading term k (y+2) x cancels, where y = 2^k - 2. *)
Lemma estimate h k x y z a g : 0<h -> h<=x -> 2<=k -> k<=y -> z<=x+1 ->
  a=(y+1)*(x+h*(x-1))+k*(y+2)*x+(h*z-h)+2 ->
  g=h+1+y*(2*x+1+2*h+k) ->
  a < x*g /\ k*(x*g) <= (k+5*x)*a.
Proof.
  intros pos hx mk ky zx bill gain. split.
  - assert (m:k*x<=y*(x*x)) by (apply Nat.mul_le_mono;[assumption|clear -pos hx;nia]).
    assert (p:2*(h*(x+1))<=y*(h*(x+1))) by (apply Nat.mul_le_mono_r;lia).
    assert (r:h*z-h<=h*x) by (clear -zx;pose proof (Nat.mul_le_mono_l _ _ h zx);nia).
    assert (d:x+h*(x-1)+h=x+h*x) by (clear -hx pos;nia).
    pose proof (f_equal (Nat.mul (y+1)) d).
    pose proof (f_equal (Nat.mul x) gain). clear gain hx mk ky zx d.
    remember (x-1) as X. remember (h*z-h) as Z. clear HeqX HeqZ. nia.
  - assert (cap:g<=(y+2)*(k+5*x)).
    { clear -hx pos gain. assert (y*(2*x+1+2*h+k)<=y*(k+5*x)) by (apply Nat.mul_le_mono_l;lia).
      nia. }
    pose proof (Nat.mul_le_mono_l _ _ (k*x) cap).
    assert (floor:k*(y+2)*x<=a) by lia.
    pose proof (Nat.mul_le_mono_l _ _ (k+5*x) floor). clear -H H0. nia.
Qed.

Theorem uniform h k D : 0<h -> 2<=k -> S (S (width h k))<=D ->
  let a:=RangeTotal.cost h k D in let x:=2^h-1 in
  (x+1)*a < x*price h k /\ k*(x*price h k) <= (k*(x+1)+5*x)*a.
Proof.
  intros pos mk deep a x.
  assert (hx:h<=x).
  { unfold x. clear -pos. induction pos;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  assert (ky:k<=2^k-2).
  { clear -mk. induction mk;[cbn;lia|]. rewrite Nat.pow_succ_r by lia. lia. }
  assert (pow:2^h=x+1) by (unfold x in *;lia).
  assert (out:2^k=(2^k-2)+2) by lia.
  assert (z:2^(h-1)<=x+1) by (rewrite <-pow;apply Nat.pow_le_mono_r;lia).
  assert (bill:a=(2^k-2+1)*(x+h*(x-1))+k*(2^k-2+2)*x+(h*2^(h-1)-h)+2).
  { unfold a. rewrite adaptive by lia.
    unfold MarkerSplit.charge,WindowExactCount.charge,WindowExact.choices.
    fold x. replace (2^k-1) with (2^k-2+1) by lia.
    rewrite (Nat.mul_add_distr_l (2^k-2+1) x (h*(x-1))),
      (Nat.mul_comm (2^k-2+1) x), (Nat.mul_comm (2^k-2+1) (h*(x-1))).
    replace (2^k-2+1+1) with (2^k-2+2) by lia. reflexivity. }
  assert (gain:saving h k=h+1+(2^k-2)*(2*x+1+2*h+k)).
  { unfold saving. rewrite Nat.pow_add_r. change (2^1) with 2.
    replace (2^h*2+2*h+k-1) with (2*x+1+2*h+k) by lia. reflexivity. }
  destruct (@estimate h k x (2^k-2) (2^(h-1)) a (saving h k)
    pos hx mk ky z bill gain) as [lo hi].
  rewrite (@difference h k D pos deep). fold a. clear -lo hi. split;nia.
Qed.

Print Assumptions adaptive.
Print Assumptions difference.
Print Assumptions growth.
Print Assumptions multiple.
Print Assumptions one.
Print Assumptions crossover.
Print Assumptions sharp.
Print Assumptions estimate.
Print Assumptions uniform.
