(** The last four additions are severely constrained if their
    output is not divisible by two, three or five. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Search Normal Four.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition sum t (a:nat) := exists u v,In u t /\ In v t /\ a=u+v.
Definition rough d := (forall n,d<>2*n) /\ (forall n,d<>3*n) /\ (forall n,d<>5*n).
Definition reach d k t := Search.current (N.of_nat d) k t=true.

Lemma zero d t : reach d 0 t -> hd 0 t=d.
Proof.
  unfold reach,Search.current. cbn [Search.limits Search.visit]. rewrite Search.head.
  destruct (N.eqb_spec (N.of_nat (hd 0 t)) (N.of_nat d));[lia|discriminate].
Qed.

Lemma step d k t : StronglySorted gt t -> reach d (S k) t ->
  hd 0 t=d \/ exists a,sum t a /\ StronglySorted gt (a::t) /\ reach d k (a::t).
Proof.
  intros sorted yes. unfold reach in yes. apply (Search.choice _ _ sorted) in yes.
  destruct yes as [eq|(u & v & i & j & lt & _ & go)];[left;lia|].
  right. exists (u+v). split;[now exists u,v|]. split;[|exact go].
  destruct t;[contradiction|]. now apply Normal.above.
Qed.

Lemma bound t y : StronglySorted gt t -> In y t -> y<=hd 0 t.
Proof. destruct t;[contradiction|apply Search.top]. Qed.
Lemma twice t a : StronglySorted gt t -> sum t a -> a<=2*hd 0 t.
Proof.
  intros order (u & v & i & j & ->).
  pose proof (@bound _ _ order i). pose proof (@bound _ _ order j). lia.
Qed.
Lemma split_sum t a b : sum (a::t) b ->
  b=2*a \/ (exists u,In u t /\ b=a+u) \/ sum t b.
Proof.
  intros (u & v & [<-|i] & [eq|j] & ->).
  - left. lia.
  - right. left. now exists v.
  - right. left. exists u. split;[assumption|lia].
  - right. right. now exists u,v.
Qed.
Lemma up t a : StronglySorted gt (a::t) -> hd 0 t<=a.
Proof.
  intros ord. destruct t;[apply Nat.le_0_l|].
  exact (@bound _ _ ord (or_intror (or_introl eq_refl))).
Qed.

Lemma two t a b : StronglySorted gt t -> StronglySorted gt (a::t) ->
  sum (a::t) b -> b=2*a \/ b<=a+hd 0 t.
Proof.
  intros s p q. pose proof (up p).
  destruct (split_sum q) as [eq|[(u & i & ->)|r]];[now left| |].
  - pose proof (@bound _ _ s i). right. lia.
  - pose proof (twice s r). right. lia.
Qed.
Lemma three t a b c : StronglySorted gt t -> StronglySorted gt (a::t) ->
  sum (b::a::t) c -> c=2*b \/ c=b+a \/ c<=b+hd 0 t \/ c<=2*a.
Proof.
  intros s p q. destruct (split_sum q) as [eq|[(u & [<-|i] & ->)|r]];auto.
  - pose proof (@bound _ _ s i). lia.
  - pose proof (twice p r) as h. cbn [hd] in h. lia.
Qed.
Lemma four t a b c d : StronglySorted gt t -> StronglySorted gt (b::a::t) ->
  sum (c::b::a::t) d -> d=2*c \/ d=c+b \/ d=c+a \/ d<=c+hd 0 t \/ d<=2*b.
Proof.
  intros s p q. destruct (split_sum q) as [eq|[(u & [<-|[<-|i]] & ->)|r]];auto.
  - pose proof (@bound _ _ s i). lia.
  - pose proof (twice p r) as h. cbn [hd] in h. lia.
Qed.

Lemma one d t : StronglySorted gt t -> reach d 1 t ->
  d=hd 0 t \/ sum t d.
Proof.
  intros s yes. destruct (@step d 0 t s yes) as [eq|(a & q & _ & last)];[auto|].
  apply zero in last. cbn [hd] in last. right. now subst a.
Qed.
Lemma final2 d t : StronglySorted gt t -> rough d -> reach d 2 t -> d<=3*hd 0 t.
Proof.
  intros s [odd _] go. destruct (step s go) as [eq|(c & x & p & next)];[lia|].
  pose proof (twice s x) as cx. destruct (one p next) as [same|y].
  - cbn [hd] in same. lia.
  - exact (@Four.two (hd 0 t) c d cx (twice p y) (two s p y) odd).
Qed.
Lemma final3 d t : StronglySorted gt t -> rough d -> reach d 3 t -> d<=5*hd 0 t.
Proof.
  intros s [odd [three' _]] go. destruct (step s go) as [eq|(b & x & p & next)];[lia|].
  pose proof (twice s x) as bx.
  destruct (step p next) as [eq|(c & y & q & last)];[cbn [hd] in eq;lia|].
  pose proof (twice p y) as cy. cbn [hd] in cy.
  destruct (one q last) as [same|z];[cbn [hd] in same;lia|].
  exact (@Four.three (hd 0 t) b c d bx cy (two s p y) (twice q z) (three s p z) odd three').
Qed.
Lemma final4 d t : StronglySorted gt t -> rough d -> reach d 4 t -> d<=9*hd 0 t.
Proof.
  intros s [odd [three' five]] go. destruct (step s go) as [eq|(a & w & p & next)];[lia|].
  pose proof (twice s w) as aw.
  destruct (step p next) as [eq|(b & x & q & next')];[cbn [hd] in eq;lia|].
  pose proof (twice p x) as bx. cbn [hd] in bx.
  destruct (step q next') as [eq|(c & y & j & last)];[cbn [hd] in eq;lia|].
  pose proof (twice q y) as cy. cbn [hd] in cy.
  destruct (one j last) as [same|z];[cbn [hd] in same;lia|].
  exact (@Four.four (hd 0 t) a b c d aw bx (two s p x) cy (three s p y)
    (twice j z) (four s q z) odd three' five).
Qed.

Theorem ceiling d k t : StronglySorted gt t -> rough d -> reach d (4+k) t ->
  d<=9*2^k*hd 0 t.
Proof.
  induction k as [|k ih] in t|-*;intros s prime go.
  - exact (@final4 d t s prime go).
  - rewrite Nat.add_succ_r in go. rewrite Nat.pow_succ_r'.
    destruct (step s go) as [eq|(a & w & p & next)].
    + assert (2^k<>0) by (apply Nat.pow_nonzero;lia). nia.
    + specialize (ih _ p prime next). cbn [hd] in ih. pose proof (twice s w). nia.
Qed.

Print Assumptions zero.
Print Assumptions step.
Print Assumptions bound.
Print Assumptions twice.
Print Assumptions split_sum.
Print Assumptions up.
Print Assumptions two.
Print Assumptions three.
Print Assumptions four.
Print Assumptions one.
Print Assumptions final2.
Print Assumptions final3.
Print Assumptions final4.
Print Assumptions ceiling.
