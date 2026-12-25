(** Free peeled arity, fixed row count. Zero is always available.
    As soon as some positive cost is requested, a register for one
    is compulsory. Every other distinct positive target needs and
    suffices with exactly one further row. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
From Live Require Import Gates.
From Live Require Boundaries.
From Peel Require Mask.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition cover n (P:nat->Prop) :=
  exists xs:list nat,NoDup xs /\ length xs<=n /\
    (forall x,In x xs -> 0<x) /\ (xs=[] \/ In 1 xs) /\
    (forall d,P d -> 0<d -> In d xs).

Lemma zeros u : incl u [0] -> total u=0.
Proof.
  unfold total. induction u as [|x u ih];intro sub;[reflexivity|].
  destruct (sub x (or_introl eq_refl)) as [<-|[]].
  exact (ih (fun i m=>sub i (or_intror m))).
Qed.

Lemma shape k t : circuit k t ->
  exists xs,t=xs++[0] /\ (forall x,In x xs -> 0<x) /\ (xs=[] \/ In 1 xs).
Proof.
  induction 1 as [|t u ok ih width sub].
  - exists []. cbn. intuition.
  - destruct ih as (xs & eq & pos & [empty|unit]);subst.
    + rewrite (zeros sub). exists [1]. cbn. intuition lia.
    + exists (S (total u)::xs). split;[reflexivity|].
      split;[intros x [<-|hit];[lia|now apply pos]|right;now right].
Qed.

Lemma necessary k n P : fits k n P -> cover n P.
Proof.
  intros (t & good & size & all).
  destruct (shape good) as (xs & eq & pos & unit). subst t.
  rewrite length_app in size. cbn [length] in size.
  exists (nodup Nat.eq_dec xs).
  split;[apply NoDup_nodup|]. split.
  - refine (Nat.le_trans _ (length xs) _ _ _);[apply NoDup_incl_length;[apply NoDup_nodup|]|lia].
    intros x mem. now apply nodup_In in mem.
  - split;[intros x hit;apply pos;now apply nodup_In in hit|]. split.
    + destruct unit as [->|seen];[now left|right;now apply nodup_In].
    + intros d want positive. apply nodup_In. specialize (all d want).
      apply in_app_iff in all as [hit|[eq|[]]];[exact hit|lia].
Qed.

Lemma copies n : total (repeat 1 n)=n.
Proof. induction n;[reflexivity|now change (S (total (repeat 1 n))=S n);rewrite IHn]. Qed.

Lemma build k xs : (forall d,In d xs -> 0<d /\ d<=S k) ->
  circuit k (xs++[1;0]).
Proof.
  induction xs as [|d xs ih];intro budget.
  - exact (@gate k [0] [] (initial k) (Nat.le_0_l _) (fun _ m=>False_rect _ m)).
  - destruct (budget d (or_introl eq_refl)) as [pos small].
    cbn [List.app]. replace d with (S (total (repeat 1 (Nat.pred d)))) by (rewrite copies;lia).
    apply gate.
    + apply ih. intros z m. apply budget. now right.
    + rewrite repeat_length. lia.
    + intros z mem. apply repeat_spec in mem. subst z. apply in_or_app. right. now left.
Qed.

Lemma sufficient n P : cover n P -> exists k,fits k n P.
Proof.
  intros (xs & _ & size & pos & [empty|unit] & all).
  - subst xs. exists 0,[0]. split;[constructor|]. split;[cbn;lia|].
    intros [|d] want;[now left|exact (False_rect _ (all _ want (Nat.lt_0_succ d)))].
  - destruct (in_split 1 xs unit) as (u & v & ->).
    exists (total (u++v)),((u++v)++[1;0]).
    split.
    + apply build. intros d mem. split.
      * apply pos. apply in_app_iff in mem as [hit|hit];apply in_or_app.
        -- now left.
        -- right. now right.
      * clear -mem. generalize dependent (u++v). intros t hit.
        unfold total. induction t as [|i t ih];[contradiction|].
        cbn [fold_right]. destruct hit as [<-|m];[lia|specialize (ih m);lia].
    + split.
      * rewrite !length_app in *. cbn [length] in *. lia.
      * intros d want. apply in_or_app. destruct d as [|d];[right;right;now left|].
        specialize (all (S d) want (Nat.lt_0_succ d)). apply in_app_iff in all as [m|[eq|m]].
        -- left. apply in_or_app. now left.
        -- right. now left.
        -- left. apply in_or_app. now right.
Qed.

Theorem exact n P : (exists k,fits k n P) <-> cover n P.
Proof. split;[intros [k fit];exact (necessary fit)|apply sufficient]. Qed.

Theorem unbounded n P : (exists k,Mask.realizes k n P) <-> cover n P.
Proof.
  rewrite <-exact. split;intros [k hit];exists k;now apply Mask.exact.
Qed.

(** If the desired positive counts are already listed, with no
    duplicates and no unit, the list length plus one is exact. *)
Theorem minimum n a xs : NoDup (1::a::xs) ->
  (forall d,In d (a::xs) -> 0<d) ->
  (cover n (fun d=>In d (a::xs)) <-> S (length (a::xs))<=n).
Proof.
  intros distinct pos. split.
  - intros (u & _ & size & _ & unit & all).
    assert (has:incl (a::xs) u) by (intros d want;apply all;auto).
    destruct unit as [->|present];[exact (False_rect _ (has a (or_introl eq_refl)))|].
    refine (Nat.le_trans _ _ _ (@NoDup_incl_length nat (1::a::xs) u distinct _) size).
    intros d [<-|m];[assumption|now apply has].
  - intro enough. exists (1::a::xs). split;[assumption|]. split;[exact enough|].
    split;[intros d [<-|m];[lia|now apply pos]|].
    split;[right;now left|intros d m _;now right].
Qed.

Lemma distinct a b : N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  NoDup [1;b;Nat.pred b;a;Nat.pred a].
Proof. intros low high. repeat constructor;cbn [In];lia. Qed.

Theorem boundaries n :
  (exists k,Mask.realizes k n Boundaries.targets) <-> 5<=n.
Proof.
  rewrite unbounded. unfold Boundaries.targets.
  exact (@minimum n eager_whnf_rounds
    [Nat.pred eager_whnf_rounds;normal_whnf_rounds;Nat.pred normal_whnf_rounds]
    (@distinct _ _ Limits.normal_cost Limits.eager_cost) Boundaries.positive).
Qed.

Print Assumptions zeros.
Print Assumptions shape.
Print Assumptions necessary.
Print Assumptions copies.
Print Assumptions build.
Print Assumptions sufficient.
Print Assumptions exact.
Print Assumptions unbounded.
Print Assumptions minimum.
Print Assumptions distinct.
Print Assumptions boundaries.
