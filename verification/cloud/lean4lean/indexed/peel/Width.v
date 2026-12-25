(** Sharp price of achieving the four policy boundaries with the
    minimum five declarations. Stage all arguments symbolically
    before instantiating the two unary budget constants. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
From Live Require Import Gates.
From Live Require Boundaries.
From Peel Require Free Mask.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma small xs : (forall x,In x xs -> x<=1) -> total xs<=length xs.
Proof.
  unfold total. induction xs as [|x xs ih];intro bound;[reflexivity|].
  pose proof (bound x (or_introl eq_refl)).
  specialize (ih (fun z h=>bound z (or_intror h))). cbn [fold_right length]. lia.
Qed.

(** The first cost above one has only zeros and ones as inputs. *)
Lemma first k t : circuit k t ->
  (forall x,In x t -> x<=1) \/ exists z,In z t /\ 1<z /\ z<=S k.
Proof.
  induction 1 as [|t u ok ih width sub].
  - left. intros x [<-|[]]. lia.
  - destruct ih as [tiny|(z & mem & lo & hi)].
    + destruct (le_dec (S (total u)) 1) as [le|lt].
      * left. intros x [<-|hit];[assumption|now apply tiny].
      * right. exists (S (total u)). split;[now left|].
        pose proof (@small u (fun x h=>tiny x (sub x h))). lia.
    + right. exists z. split;[now right|auto].
Qed.

Definition targets a b d:=In d [b;Nat.pred b;a;Nat.pred a].

Lemma lower k a b : 12<=a -> b=10*a -> fits k 5 (targets a b) -> a-2<=k.
Proof.
  intros lo eq (t & ok & len & all).
  assert (found:In b t) by (apply all;now left).
  assert (has:incl [0;1;b;Nat.pred b;a;Nat.pred a] t).
  { destruct (Free.shape ok) as (u & form & pos & unit). subst t.
    intros d [<-|[<-|want]].
    - apply in_or_app. right. now left.
    - apply in_or_app. left. destruct unit as [->|present];[cbn in found;lia|exact present].
    - exact (all _ want). }
  assert (uniq:NoDup [0;1;b;Nat.pred b;a;Nat.pred a]).
  { repeat constructor;cbn [In];lia. }
  pose proof (NoDup_length_incl uniq len has) as prices.
  destruct (first ok) as [tiny|(z & seen & bot & top)].
  - specialize (tiny b found). lia.
  - specialize (prices _ seen). cbn [In] in prices. lia.
Qed.

Lemma put k t d xs : circuit k t -> length xs<=k -> incl xs t ->
  d=S (total xs) -> circuit k (d::t).
Proof. intros prior width sub ->. now apply gate. Qed.

(** One row of a-2 unit operands gives a-1. One further step
    gives a. Eight copies of a and two of a-1 give b-1, and one
    further step gives b. *)
Lemma construct k a b : 12<=a -> b=10*a -> a-2<=k ->
  circuit k [b;Nat.pred b;a;Nat.pred a;1;0].
Proof.
  intros lo eq wide.
  assert (unit:circuit k [1;0])
    by exact (@gate k [0] [] (initial k) (Nat.le_0_l _) (fun _ h=>False_rect _ h)).
  assert (first:circuit k [Nat.pred a;1;0]).
  { apply put with (xs:=repeat 1 (a-2));[exact unit|now rewrite repeat_length| |].
    - intros x h. apply repeat_spec in h. subst. now left.
    - rewrite Free.copies. lia. }
  assert (second:circuit k [a;Nat.pred a;1;0]).
  { apply put with (xs:=[Nat.pred a]);[exact first|cbn;lia| |].
    - intros x [<-|[]]. now left.
    - unfold total. cbn [fold_right]. lia. }
  assert (third:circuit k [Nat.pred b;a;Nat.pred a;1;0]).
  { apply put with (xs:=[a;a;a;a;a;a;a;a;Nat.pred a;Nat.pred a]);
      [exact second|cbn [length];lia| |].
    - intros x h. cbn [In] in *. tauto.
    - unfold total. cbn [fold_right]. lia. }
  apply put with (xs:=[Nat.pred b]);[exact third|cbn;lia| |].
  - intros x [<-|[]]. now left.
  - unfold total. cbn [fold_right]. lia.
Qed.

Theorem symbolic k a b : 12<=a -> b=10*a ->
  (fits k 5 (targets a b) <-> a-2<=k).
Proof.
  intros lo eq. split;[now apply lower with (b:=b)|intro width].
  exists [b;Nat.pred b;a;Nat.pred a;1;0].
  split;[now apply construct|]. split;[constructor|].
  unfold targets. intros d hit. cbn [In] in *. tauto.
Qed.

Lemma numeric k a b : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  (fits k 5 (targets a b) <-> (99998<=N.of_nat k)%N).
Proof.
  intros low high. rewrite (@symbolic k a b ltac:(lia) ltac:(lia)). lia.
Qed.

Theorem exact k : Mask.realizes k 5 Boundaries.targets <-> (99998<=N.of_nat k)%N.
Proof.
  rewrite Mask.exact. exact (@numeric k _ _ Limits.normal_cost Limits.eager_cost).
Qed.

Print Assumptions small.
Print Assumptions first.
Print Assumptions lower.
Print Assumptions put.
Print Assumptions construct.
Print Assumptions symbolic.
Print Assumptions numeric.
Print Assumptions exact.
