(** Checked inventory through 34 nodes. Count all shapes, including
    trees with zero or one, and retain every eager overflow. The
    displayed order is the increasing split order of BoundEnum. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
From Grove Require Import Forest.
From Grove Require Bound BoundEnum BoundUnique.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint block n q:=
  match q with num k=>n<=?k | join l r=>block n l && block n r end.
Fixpoint allow n x:=
  match x with base=>true | push q y=>block n q && allow n y end.
Definition exceeds x:=(1000000<?Bound.rounds x)%N.
Definition all:=BoundEnum.through 15.
Definition inventory n:=filter (allow n) all.
Definition over x:=eager_whnf_rounds<uses x+2.

Lemma block_ok n q : block n q=true <-> good n q.
Proof.
  induction q as [k|l ih r j];[apply Nat.leb_le|].
  cbn [block good]. now rewrite andb_true_iff,ih,j.
Qed.

Lemma allow_ok n x : allow n x=true <-> valid n x.
Proof.
  induction x as [|q y ih];[now split|].
  cbn [allow valid]. now rewrite andb_true_iff,block_ok,ih.
Qed.

Lemma exceeds_ok x : exceeds x=true <-> over x.
Proof.
  unfold exceeds,over,Bound.rounds. rewrite N.ltb_lt,<-Nat.compare_lt_iff,
    Nat2N.inj_compare,N.compare_lt_iff,Limits.eager_cost,Nat2N.inj_add,Bound.correct. reflexivity.
Qed.

Theorem covers n x : In x (inventory n) <-> size x<=34 /\ valid n x.
Proof.
  unfold inventory,all. rewrite filter_In,BoundEnum.exact,allow_ok. reflexivity.
Qed.

Theorem distinct n : NoDup (inventory n).
Proof. apply NoDup_filter,BoundUnique.unique. Qed.

Definition triple i j k:=push (join (join (num i) (num j)) (num k)) base.
Definition eight:=[triple 3 3 2;triple 2 4 3;triple 3 3 3;triple 4 2 3;
  triple 2 5 2;triple 3 4 2;triple 4 3 2;triple 5 2 2].

Inductive report:=stats (total positive strict:N) (excess:list input).
Definition bump b n:=if b:bool then N.succ n else n.
Fixpoint inspect (xs:list input):=
  match xs with
  | []=>stats 0 0 0 []
  | x::tail=>
    match inspect tail with
    | stats a b c ys=>stats (N.succ a) (bump (allow 1 x) b) (bump (allow 2 x) c)
      (if exceeds x then x::ys else ys)
    end
  end.

Lemma measure xs : inspect xs=stats (N.of_nat (length xs))
  (N.of_nat (length (filter (allow 1) xs))) (N.of_nat (length (filter (allow 2) xs)))
  (filter exceeds xs).
Proof.
  induction xs as [|x xs ih];[reflexivity|]. cbn [inspect]. rewrite ih.
  cbn [length filter]. unfold bump.
  destruct (allow 1 x),(allow 2 x);cbn [length];now rewrite !Nat2N.inj_succ.
Qed.

Lemma sweep : inspect all=stats 30995 1076 185 eight.
Proof. vm_compute. reflexivity. Qed.

Lemma parts xs a b c ys : inspect xs=stats a b c ys ->
  N.of_nat (length xs)=a /\ N.of_nat (length (filter (allow 1) xs))=b /\
  N.of_nat (length (filter (allow 2) xs))=c /\ filter exceeds xs=ys.
Proof.
  rewrite measure. intro eq. injection eq as h i j k. tauto.
Qed.

Theorem counts : N.of_nat (length all)=30995%N /\
  N.of_nat (length (inventory 1))=1076%N /\
  N.of_nat (length (inventory 2))=185%N /\
  filter exceeds all=eight.
Proof.
  exact (@parts _ _ _ _ _ sweep).
Qed.

Theorem overflow x : size x<=34 -> (over x <-> In x eight).
Proof.
  intro small. pose proof (proj2 (BoundEnum.exact 15 x) small) as mem.
  destruct counts as (_&_&_&same). rewrite <-same,filter_In,exceeds_ok.
  unfold all. tauto.
Qed.

Lemma commute n ys : filter exceeds (filter (allow n) ys)=filter (allow n) (filter exceeds ys).
Proof.
  induction ys as [|x ys ih];[reflexivity|]. cbn [filter].
  destruct (allow n x) eqn:a,(exceeds x) eqn:b;cbn [filter];now rewrite ?a,?b,ih.
Qed.

Theorem positive n : n<=2 -> filter exceeds (inventory n)=eight.
Proof.
  intro le. unfold inventory. rewrite commute,(proj2 (proj2 (proj2 counts))).
  assert (n=0 \/ n=1 \/ n=2) as [->|[->| ->]] by lia;reflexivity.
Qed.

Print Assumptions block_ok.
Print Assumptions allow_ok.
Print Assumptions exceeds_ok.
Print Assumptions covers.
Print Assumptions distinct.
Print Assumptions measure.
Print Assumptions sweep.
Print Assumptions parts.
Print Assumptions counts.
Print Assumptions overflow.
Print Assumptions commute.
Print Assumptions positive.
