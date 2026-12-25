(** One extra declaration cuts the minimum peeled arity from
    99,998 to 329. The impossibility proof uses a gap between
    consecutive sums of the two factors, without finite search. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
From Live Require Import Gates.
From Live Require Boundaries Weights.
From Peel Require Mask Free Width.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma inputs k t : circuit k t -> forall d,0<d -> In d t ->
  exists u,incl u t /\ length u<=k /\ d=S (total u).
Proof.
  induction 1 as [|t u ok ih width sub];intros d pos mem.
  - destruct mem as [<-|[]]. lia.
  - destruct mem as [<-|seen].
    + exists u. split;[intros i h;right;now apply sub|auto].
    + destruct (ih d pos seen) as (v & inc & lo & eq).
      exists v. split;[intros i h;right;now apply inc|auto].
Qed.

Lemma factors u m : incl u [0;1;m] ->
  exists p q,p+q<=length u /\ total u=p*m+q.
Proof.
  induction u as [|x u ih];intro sub.
  - exists 0,0. split;constructor.
  - destruct (ih (fun i h=>sub i (or_intror h))) as (p & q & width & cost).
    change (exists i j,i+j<=S (length u) /\ x+total u=i*m+j).
    destruct (sub x (or_introl eq_refl)) as [<-|[<-|[<-|[]]]].
    + exists p,q. split;lia.
    + exists p,(S q). split;lia.
    + exists (S p),q. rewrite Nat.mul_succ_l. split;lia.
Qed.

(** If p+m<=632 then pm<=316^2. If p+m>=633 then
    (329-p)(329-m)>=0 forces pm>=329*304. *)
Lemma gap p m q : m<=329 -> p+q<=328 ->
  p*m+q<=316*316+25 \/ 329*304<=p*m+q.
Proof.
  intros small sum. destruct (le_dec (p+m) 632).
  - left. destruct (le_dec p 302);[nia|].
    assert (square:p*m<=316*316).
    { assert (step:p*m<=p*(632-p)) by nia.
      destruct (le_dec p 316).
      - pose proof (Nat.le_0_l ((316-p)*(316-p))). nia.
      - pose proof (Nat.le_0_l ((p-316)*(p-316))). nia. }
    lia.
  - right. pose proof (Nat.le_0_l ((329-p)*(329-m))). nia.
Qed.

Lemma impossible p m q : m<=329 -> p+q<=328 ->
  N.of_nat (p*m+q)=99998%N -> False.
Proof.
  intros small sum target.
  assert (lo:(N.of_nat (316*316+25)<99998)%N).
  { rewrite Nat2N.inj_add,Nat2N.inj_mul. reflexivity. }
  assert (hi:(99998<N.of_nat (329*304))%N).
  { rewrite Nat2N.inj_mul. reflexivity. }
  destruct (@gap p m q small sum);lia.
Qed.

Lemma lower k a b : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  fits k 6 (Width.targets a b) -> 329<=k.
Proof.
  intros normal eager (t & ok & len & all).
  destruct (le_dec 329 k);[assumption|exfalso].
  assert (found:In b t) by (apply all;now left).
  destruct (Width.first ok) as [tiny|(m & seen & bot & top)].
  { specialize (tiny b found). lia. }
  assert (has:incl [0;1;m;b;Nat.pred b;a;Nat.pred a] t).
  { destruct (Free.shape ok) as (u & form & pos & unit). subst t.
    intros d [<-|[<-|[<-|want]]].
    - apply in_or_app. right. now left.
    - apply in_or_app. left. destruct unit as [->|present];[cbn in found;lia|exact present].
    - exact seen.
    - exact (all _ want). }
  assert (uniq:NoDup [0;1;m;b;Nat.pred b;a;Nat.pred a]).
  { repeat constructor;cbn [In];lia. }
  pose proof (NoDup_length_incl uniq len has) as prices.
  assert (want:In (Nat.pred a) t) by (apply all;unfold Width.targets;cbn [In];tauto).
  destruct (@inputs k t ok (Nat.pred a) ltac:(lia) want) as (u & sub & width & eq).
  assert (few:incl u [0;1;m]).
  { intros x mem. pose proof (@Weights.argument x u mem).
    specialize (prices _ (sub _ mem)). cbn [In] in *. lia. }
  destruct (@factors u m few) as (p & q & sum & cost).
  apply (@impossible p m q);lia.
Qed.

Lemma copies x n : total (repeat x n)=n*x.
Proof.
  induction n as [|n ih];[reflexivity|].
  change (x+total (repeat x n)=S n*x). rewrite Nat.mul_succ_l,ih. lia.
Qed.

Lemma append xs ys : total (xs++ys)=total xs+total ys.
Proof. unfold total. induction xs;[reflexivity|cbn [List.app fold_right];lia]. Qed.

Lemma upper k a b : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  329<=k -> circuit k [b;Nat.pred b;a;Nat.pred a;330;1;0].
Proof.
  intros normal eager wide.
  assert (first:circuit k [330;1;0]).
  { apply (@Free.build k [330]). intros z [<-|[]]. lia. }
  assert (next:circuit k [Nat.pred a;330;1;0]).
  { apply Width.put with (xs:=repeat 330 303++repeat 1 8);[exact first| | |].
    - rewrite length_app,!repeat_length. lia.
    - intros x mem. apply in_app_iff in mem as [hit|hit];apply repeat_spec in hit;subst x.
      + now left.
      + right. now left.
    - rewrite append,!copies. lia. }
  assert (second:circuit k [a;Nat.pred a;330;1;0]).
  { apply Width.put with (xs:=[Nat.pred a]);[exact next|cbn;lia| |].
    - intros x [<-|[]]. now left.
    - unfold total. cbn [fold_right]. lia. }
  assert (third:circuit k [Nat.pred b;a;Nat.pred a;330;1;0]).
  { apply Width.put with (xs:=[a;a;a;a;a;a;a;a;Nat.pred a;Nat.pred a]);
      [exact second|cbn [length];lia| |].
    - intros x h. cbn [In] in *. tauto.
    - unfold total. cbn [fold_right]. lia. }
  apply Width.put with (xs:=[Nat.pred b]);[exact third|cbn;lia| |].
  - intros x [<-|[]]. now left.
  - unfold total. cbn [fold_right]. lia.
Qed.

Theorem numeric k a b : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  (fits k 6 (Width.targets a b) <-> 329<=k).
Proof.
  intros low high. split;[exact (@lower k a b low high)|intro wide].
  exists [b;Nat.pred b;a;Nat.pred a;330;1;0].
  split;[exact (@upper k a b low high wide)|]. split;[constructor|].
  unfold Width.targets. intros d hit. cbn [In] in *. tauto.
Qed.

Theorem exact k : Mask.realizes k 6 Boundaries.targets <-> 329<=k.
Proof. rewrite Mask.exact. exact (@numeric k _ _ Limits.normal_cost Limits.eager_cost). Qed.

Print Assumptions inputs.
Print Assumptions factors.
Print Assumptions gap.
Print Assumptions impossible.
Print Assumptions lower.
Print Assumptions copies.
Print Assumptions append.
Print Assumptions upper.
Print Assumptions numeric.
Print Assumptions exact.
