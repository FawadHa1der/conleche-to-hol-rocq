(** Finish a search with two additions left. Unless the output is
    twice a newly computed register, it uses at most three original
    registers. The sorted suffix still contains both smaller operands
    when the outer loop reaches the largest one. *)
From Stdlib Require Import List Arith Lia NArith Sorting.Sorted.
From Count Require Import Odd Search Envelope.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Local Open Scope N_scope.
Fixpoint contains (target:N) (s:list N) :=
  match s with
  | []=>false
  | x::xs=>match N.compare target x with
           | Eq=>true
           | Lt=>contains target xs
           | Gt=>false
           end
  end.

Fixpoint duo (target lower:N) (s:list N) :=
  match s with
  | []=>false
  | x::xs=>if x<?lower then false else
    if (if x<?target then contains (target-x) s else x=?target)
    then true else duo target lower xs
  end.

Fixpoint trio (target lower:N) (s:list N) :=
  match s with
  | []=>false
  | x::xs=>if x<?lower then false else
    if x=?target then true else
    let rem:=target-x in
    if duo rem (N.div2 (N.succ rem)) s then true else trio target lower xs
  end.
Local Close Scope N_scope.

Lemma found t y : StronglySorted gt t -> In y t ->
  contains (N.of_nat y) (map N.of_nat t)=true.
Proof.
  induction 1 as [|x t sorted ih all];intro hit;[contradiction|].
  pose proof (@top x t y (SSorted_cons _ sorted all) hit).
  cbn [map contains]. destruct (N.compare_spec (N.of_nat y) (N.of_nat x));[reflexivity| |lia].
  apply ih. destruct hit;[lia|assumption].
Qed.

Lemma keep a t x y : Forall (gt a) t -> In x t ->
  y<=x -> In y (a::t) -> In y t.
Proof.
  intros all hit le [eq|i];[|assumption].
  apply Forall_forall with (x:=x) in all;[lia|assumption].
Qed.

Lemma pair t x y d : StronglySorted gt t -> In x t -> (In y t \/ y=0) ->
  y<=x -> d=x+y ->
  duo (N.of_nat d) (N.div2 (N.succ (N.of_nat d))) (map N.of_nat t)=true.
Proof.
  induction 1 as [|a t sorted ih all];intros i j le eq;[contradiction|].
  pose proof (@top a t x (SSorted_cons _ sorted all) i).
  pose proof (N.div2_odd (N.succ (N.of_nat d))).
  cbn [map duo]. destruct (N.ltb_spec (N.of_nat a) (N.div2 (N.succ (N.of_nat d))));[lia|].
  rewrite first. destruct i as [<-|i].
  - left. destruct (N.ltb_spec (N.of_nat a) (N.of_nat d)).
    + replace (N.of_nat d-N.of_nat a)%N with (N.of_nat y) by lia.
      apply (@found (a::t) y);[now constructor|]. destruct j;[assumption|lia].
    + apply N.eqb_eq. lia.
  - right. apply ih;try assumption. destruct j as [hit|zero];[left|now right].
    exact (@keep a t x y all i le hit).
Qed.

Lemma triple t x y z d : StronglySorted gt t ->
  In x t -> (In y t \/ y=0) -> (In z t \/ z=0) ->
  z<=y -> y<=x -> d=x+y+z ->
  trio (N.of_nat d) (low 2 (N.of_nat d)) (map N.of_nat t)=true.
Proof.
  induction 1 as [|a t sorted ih all];intros i j k zy yx eq;[contradiction|].
  pose proof (@top a t x (SSorted_cons _ sorted all) i).
  assert (ok:(low 2 (N.of_nat d)<=N.of_nat a)%N).
  { rewrite low_le. change (N.of_nat d<=3*N.of_nat a)%N. lia. }
  cbn [map trio]. destruct (N.ltb_spec (N.of_nat a) (low 2 (N.of_nat d)));[lia|].
  destruct (N.eqb_spec (N.of_nat a) (N.of_nat d));[reflexivity|].
  rewrite first. destruct i as [<-|i].
  - left. replace (N.of_nat d-N.of_nat a)%N with (N.of_nat (y+z)) by lia.
    apply (@pair (a::t) y z);try assumption;[now constructor| |reflexivity].
    destruct j;[assumption|lia].
  - right. apply ih;try assumption.
    + destruct j as [hit|zero];[left|now right]. exact (@keep a t x y all i yx hit).
    + destruct k as [hit|zero];[left|now right]. exact (@keep a t x z all i ltac:(lia) hit).
Qed.

Lemma sum_hit t d z : StronglySorted gt t -> sum t d -> (In z t \/ z=0) ->
  trio (N.of_nat (d+z)) (low 2 (N.of_nat (d+z))) (map N.of_nat t)=true.
Proof.
  intros order (x & y & i & j & ->) k.
  destruct (Nat.le_ge_cases x y) as [xy|yx].
  - destruct (Nat.le_ge_cases z x) as [zx|xz].
    + apply (@triple t y x z);auto;lia.
    + destruct (Nat.le_ge_cases z y) as [zy|yz].
      * apply (@triple t y z x);auto;lia.
      * destruct k as [k|k].
        -- apply (@triple t z y x);auto;lia.
        -- apply (@triple t y x z);auto;lia.
  - destruct (Nat.le_ge_cases z y) as [zy|yz].
    + apply (@triple t x y z);auto;lia.
    + destruct (Nat.le_ge_cases z x) as [zx|xz].
      * apply (@triple t x z y);auto;lia.
      * destruct k as [k|k].
        -- apply (@triple t z x y);auto;lia.
        -- apply (@triple t x y z);auto;lia.
Qed.

Lemma sum_only t d : StronglySorted gt t -> sum t d ->
  trio (N.of_nat d) (low 2 (N.of_nat d)) (map N.of_nat t)=true.
Proof.
  intros order hit. pose proof (@sum_hit t d 0 order hit (or_intror eq_refl)).
  now rewrite Nat.add_0_r in H.
Qed.

Theorem finish t d : StronglySorted gt t -> Envelope.rough d -> Envelope.reach d 2 t ->
  trio (N.of_nat d) (Odd.low 2 (N.of_nat d)) (map N.of_nat t)=true.
Proof.
  intros order [odd _] go. destruct (step order go) as [eq|(a & q & sorted & last)].
  - destruct t as [|x xs];cbn [hd] in eq.
    + exfalso. apply (odd 0). lia.
    + apply (@triple (x::xs) x 0 0);[exact order|now left|now right|now right|lia|lia|lia].
  - destruct (one sorted last) as [eq|r].
    + cbn [hd] in eq. subst d. now apply sum_only.
    + destruct (split_sum r) as [bad|[(z & k & ->)|hit]].
      * exfalso. now apply (odd a).
      * now apply sum_hit;auto.
      * now apply sum_only.
Qed.

Print Assumptions found.
Print Assumptions keep.
Print Assumptions pair.
Print Assumptions triple.
Print Assumptions sum_hit.
Print Assumptions sum_only.
Print Assumptions finish.
