(** A price cut that removes rows and repairs all surviving references.
    The shape below uses the actual number of declarations, so replacing
    high rows by zero-expense identities would lose information. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Slots Require Import Implement.
From Forty Require Slice Gap JointPrice.
From Zeta Require JointTest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition low a (ss:list nat) := filter (fun x=>x<=?a) ss.
Definition high a (ss:list nat) := filter (fun x=>a<?x) ss.

Lemma rewrite_word a ss w : below (length ss) w -> pay ss w<=a ->
  exists v,below (length (low a ss)) v /\ length v=length w /\
           pay (low a ss) v=pay ss w.
Proof.
  induction 1 as [|i w ok vis ih].
  - intros _. exists []. split;[constructor|auto].
  - cbn [pay]. intro cap.
    assert (mem:In (nth i ss 0) (low a ss)).
    { apply filter_In. split;[now apply nth_In|apply Nat.leb_le;lia]. }
    destruct (In_nth _ _ 0 mem) as (j & lt & eq).
    destruct (ih ltac:(lia)) as (v & ready & len & price).
    exists (j::v). split;[now constructor|].
    cbn [length pay]. now rewrite eq,len,price.
Qed.

Theorem project gs a : valid gs ->
  exists ys,valid ys /\ expense ys=Slice.bill gs a /\ scores ys=low a (scores gs).
Proof.
  induction gs as [|w gs ih].
  - intros _. exists []. exact (conj I (conj eq_refl eq_refl)).
  - intros [vis ok]. destruct (ih ok) as (ys & good & cost & ss).
    cbn [Slice.bill scores]. unfold low in *. rewrite filter_app.
    cbn [filter]. destruct (Nat.leb_spec (S (pay (scores gs) w)) a) as [le|gt].
    + rewrite <-scores_length in vis.
      destruct (@rewrite_word a _ _ vis ltac:(lia)) as (v & ready & len & found).
      unfold low in ready,found. rewrite <-ss,scores_length in ready.
      exists (v::ys). split;[now split|]. split.
      * change (length v+expense ys=Slice.bill gs a+length w). lia.
      * cbn [scores]. now rewrite ss,found.
    + exists ys. split;[assumption|]. now rewrite app_nil_r,Nat.add_0_r.
Qed.

Lemma partition a ss : length (low a ss)+length (high a ss)=length ss.
Proof.
  unfold low,high. induction ss as [|x ss ih];[reflexivity|].
  cbn [filter length]. destruct (Nat.leb_spec x a),(Nat.ltb_spec a x);cbn [length];lia.
Qed.

(** Every row whose score exceeds 1 + k*a and which spends at
    most k references needs a previous score strictly between a
    and its own score. *)
Lemma large_operand ss w a : length w*a<pay ss w ->
  exists x,In x ss /\ a<x /\ x<=pay ss w.
Proof.
  induction w as [|i w ih];cbn [length pay];[lia|].
  rewrite Nat.mul_succ_l. intro big.
  destruct (le_dec (nth i ss 0) a) as [small|gt].
  - destruct (ih ltac:(lia)) as (x & mem & lo & hi).
    exists x. split;[exact mem|lia].
  - exists (nth i ss 0). split;[|lia]. apply nth_In.
    destruct (lt_dec i (length ss)) as [lt|ge];[assumption|].
    rewrite nth_overflow in gt by lia. lia.
Qed.

Lemma interior gs a b k : a<b -> S (k*a)<b ->
  Slice.bill gs b<=Slice.bill gs a+k -> In b (scores gs) ->
  exists x,In x (scores gs) /\ a<x /\ x<b.
Proof.
  intros lt big. induction gs as [|w gs ih];[intros _ []|].
  cbn [Slice.bill scores]. intros cap hit. apply in_app_iff in hit as [old|[eq|[]]].
  - assert (room:Slice.bill gs b<=Slice.bill gs a+k).
    { destruct (Nat.leb_spec (S (pay (scores gs) w)) b),
               (Nat.leb_spec (S (pay (scores gs) w)) a);lia. }
    destruct (ih room old) as (x & mem & gap).
    exists x. split;[apply in_or_app;now left|exact gap].
  - rewrite eq,Nat.leb_refl,(proj2 (Nat.leb_gt b a) lt) in cap.
    pose proof (@Slice.mono gs a b ltac:(lia)).
    assert (fit:length w*a<=k*a) by (apply Nat.mul_le_mono_r;lia).
    destruct (@large_operand (scores gs) w a ltac:(lia)) as (x & mem & lo & hi).
    exists x. split;[apply in_or_app;now left|lia].
Qed.

Lemma top_four ss a b x : 0<a -> a<b -> a<x -> x<Nat.pred b ->
  In a ss -> In b ss -> In (Nat.pred b) ss -> In x ss -> 4<=length (high (Nat.pred a) ss).
Proof.
  intros pos lt lo hi ma mb mp mx.
  assert (uniq:NoDup [a;x;Nat.pred b;b]) by (repeat constructor;cbn [In];lia).
  refine (@NoDup_incl_length nat [a;x;Nat.pred b;b] _ uniq _).
  intros y hit. apply filter_In. split.
  - cbn [In] in hit. destruct hit as [<-|[<-|[<-|[<-|[]]]]];assumption.
  - apply Nat.ltb_lt. cbn [In] in hit. lia.
Qed.

Lemma symbolic gs a b : valid gs -> expense gs<=40 ->
  N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  incl [b;Nat.pred b;a;Nat.pred a] (scores gs) ->
  exists ys,valid ys /\ expense ys<=31 /\ length ys+4<=length gs /\
    In (Nat.pred a) (scores ys).
Proof.
  intros ok budget small big all.
  assert (ha:In a (scores gs)) by (apply all;cbn [In];auto).
  assert (hb:In b (scores gs)) by (apply all;now left).
  assert (pa:In (Nat.pred a) (scores gs)) by (apply all;cbn [In];auto).
  assert (pb:In (Nat.pred b) (scores gs)) by (apply all;cbn [In];auto).
  pose proof (@JointPrice.first gs (Nat.pred a) ok pa ltac:(lia)).
  pose proof (@Slice.strict gs (Nat.pred a) a ltac:(lia) ltac:(lia) ha).
  pose proof (@Gap.gap gs a (Nat.pred b) ltac:(lia) ltac:(lia) pb).
  pose proof (@Slice.strict gs (Nat.pred b) b ltac:(lia) ltac:(lia) hb).
  pose proof (Slice.total gs b).
  destruct (@interior gs a (Nat.pred b) 7 ltac:(lia) ltac:(lia) ltac:(lia) pb)
    as (x & mem & l & h).
  pose proof (@top_four (scores gs) a b x ltac:(lia) ltac:(lia) l h ha hb pb mem) as four.
  destruct (@project gs (Nat.pred a) ok) as (ys & good & amount & eq).
  exists ys. split;[assumption|]. split;[lia|]. split.
  - pose proof (partition (Nat.pred a) (scores gs)) as total.
    rewrite <-eq,!scores_length in total. lia.
  - rewrite eq. apply filter_In. split;[assumption|apply Nat.leb_refl].
Qed.

Theorem slice gs : valid gs -> expense gs<=40 -> incl JointTest.targets (scores gs) ->
  exists ys,valid ys /\ expense ys<=31 /\ length ys+4<=length gs /\
    In (Nat.pred normal_whnf_rounds) (scores ys).
Proof.
  intros ok cost. exact (@symbolic gs _ _ ok cost Limits.normal_cost Limits.eager_cost).
Qed.

Print Assumptions rewrite_word.
Print Assumptions project.
Print Assumptions partition.
Print Assumptions large_operand.
Print Assumptions interior.
Print Assumptions top_four.
Print Assumptions symbolic.
Print Assumptions slice.
