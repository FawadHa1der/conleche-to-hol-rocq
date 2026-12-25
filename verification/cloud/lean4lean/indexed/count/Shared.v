(** Minimize the number of registers when one table must support
    both sides of both round limits. Arguments here are weights,
    one greater than the corresponding expansion counts. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Import Chain.
From Count Require Normal Search Certificate.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition budget p targets := forall t,chain t -> StronglySorted gt t ->
  incl targets t -> p<=length t.

Lemma reach a xs p : budget p (a::xs) -> Forall (fun x=>x<=a) xs ->
  forall t,chain t -> StronglySorted gt t -> incl (a::xs) t ->
    hd 0 t<=a*2^(length t-p).
Proof.
  intros min bound t ch. induction ch as [|t u v ok ih left right];intros sorted sub.
  - destruct (sub a (or_introl eq_refl)) as [<-|[]].
    cbn [hd]. pose proof (Nat.pow_nonzero 2 (length [1]-p) ltac:(lia)). lia.
  - cbn [hd]. destruct (le_dec (u+v) a).
    + pose proof (Nat.pow_nonzero 2 (length ((u+v)::t)-p) ltac:(lia)).
      nia.
    + inversion sorted as [|? ? order _];subst.
      assert (smaller:incl (a::xs) t).
      { intros z member. destruct (sub z member) as [bad|hit];[|assumption].
        destruct member as [eq|m];[lia|]. apply Forall_forall with (x:=z) in bound;[lia|exact m]. }
      specialize (ih order smaller). specialize (min t ok order smaller).
      replace (length ((u+v)::t)-p) with (S (length t-p)) by (cbn [length];lia).
      rewrite Nat.pow_succ_r'. destruct t as [|x t];[contradiction|].
      pose proof (@Search.top x t u order left). pose proof (@Search.top x t v order right).
      cbn [hd] in ih. nia.
Qed.

Lemma advance p a xs b k : budget p (a::xs) -> Forall (fun x=>x<=a) xs ->
  a*2^k<b -> budget (S k+p) (b::a::xs).
Proof.
  intros min bound lt t ch ord sub.
  assert (smaller:incl (a::xs) t) by (intros y i;apply sub;now right).
  pose proof (@reach a xs p min bound t ch ord smaller) as upper.
  assert (lo:b<=hd 0 t).
  { pose proof (sub b (or_introl eq_refl)) as mem. destruct t as [|x t];[contradiction|exact (@Search.top x t b ord mem)]. }
  destruct (le_dec (length t-p) k) as [le|];[|lia].
  pose proof (@Nat.pow_le_mono_r 2 (length t-p) k ltac:(lia) le). nia.
Qed.

Lemma start a : N.of_nat a=100000%N -> Search.test 19 100000%N=false -> budget 21 [a].
Proof.
  intros eq no t ch order sub. destruct a as [|d];[discriminate eq|].
  destruct (le_dec 21 (length t));[assumption|].
  assert (short:fits 19 d) by (exists t;split;[assumption|];split;[lia|apply sub;now left]).
  apply Search.search in short. rewrite eq,no in short. discriminate short.
Qed.

Definition registers := [1000001;1000000;800000;400000;200000;100001]%N ++ Certificate.before.

Definition together n a b c d :=
  exists t, chain t /\ length t<=S n /\ StronglySorted gt t /\ incl [d;c;b;a] t.

Theorem exact n a b c d :
  N.of_nat a=100000%N -> N.of_nat b=100001%N -> N.of_nat c=1000000%N ->
  N.of_nat d=1000001%N -> Search.test 19 100000%N=false ->
  (together n a b c d <-> 26<=n).
Proof.
  intros ea eb ec ed no. split.
  - intros (t & ch & len & order & sub).
    pose proof (@start _ ea no) as first.
    pose proof (@advance 21 a [] b 0 first (Forall_nil _) ltac:(cbn [Nat.pow];lia)) as second.
    pose proof (@advance 22 b [a] c 3 second ltac:(repeat constructor;lia) ltac:(cbn [Nat.pow];lia)) as third.
    pose proof (@advance 26 c [b;a] d 0 third ltac:(repeat constructor;lia) ltac:(cbn [Nat.pow];lia)) as last.
    specialize (last t ch order sub). lia.
  - intro enough.
    pose proof (@Certificate.sound registers ltac:(vm_compute;reflexivity)) as valid.
    destruct (Normal.arrange valid) as (s & ch & ord & len & same).
    exists s. split;[assumption|]. split.
    + rewrite length_map in len. change (length registers) with 27 in len. lia.
    + split;[exact ord|]. intros z i. apply same. rewrite <-(Nat2N.id z). apply in_map.
      destruct i as [<-|[<-|[<-|[<-|[]]]]];[rewrite ed|rewrite ec|rewrite eb|rewrite ea];
        unfold registers,Certificate.before;cbn [app];repeat (first [left;reflexivity|right]).
Qed.

Print Assumptions reach.
Print Assumptions advance.
Print Assumptions start.
Print Assumptions exact.

Example cost19 : Search.test 19 100000%N=false.
Proof. vm_compute. reflexivity. Qed.

Theorem boundaries n a b c d :
  N.of_nat a=100000%N -> N.of_nat b=100001%N -> N.of_nat c=1000000%N ->
  N.of_nat d=1000001%N -> (together n a b c d <-> 26<=n).
Proof. intros ea eb ec ed. exact (@exact n a b c d ea eb ec ed cost19). Qed.

Print Assumptions cost19.
Print Assumptions boundaries.
