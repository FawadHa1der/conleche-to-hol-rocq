(** The possible high outputs of two, three and four consecutive
    binary additions. The obstruction records the exact multiple
    of an earlier register. No assumption about powers of two is
    needed for the bound on the older registers. *)
From Stdlib Require Import Arith Lia.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma high_two m c d :
  c<=2*m -> (d=2*c \/ d<=c+m) ->
  d>3*m -> d=2*c.
Proof. lia. Qed.

Lemma high_three m b c d :
  b<=2*m ->
  c<=2*b -> (c=2*b \/ c<=b+m) ->
  (d=2*c \/ d=c+b \/ d<=c+m \/ d<=2*b) ->
  d>5*m -> d=2*c \/ d=3*b.
Proof. lia. Qed.

Lemma high_four m a b c d :
  a<=2*m ->
  b<=2*a -> (b=2*a \/ b<=a+m) ->
  c<=2*b -> (c=2*b \/ c=b+a \/ c<=b+m \/ c<=2*a) ->
  (d=2*c \/ d=c+b \/ d=c+a \/ d<=c+m \/ d<=2*b) ->
  d>9*m -> d=2*c \/ d=3*b \/ d=5*a.
Proof.
  intros bound ub shape_b uc shape_c [twice|[next|[skip|[small|old]]]] high.
  - now left.
  - destruct shape_c as [twice|[next_c|[small_c|old_c]]].
    + right. left. lia.
    + right. right. lia.
    + lia.
    + lia.
  - right. right. lia.
  - lia.
  - lia.
Qed.

Theorem two m c d :
  c<=2*m -> d<=2*c -> (d=2*c \/ d<=c+m) ->
  (forall n,d<>2*n) -> d<=3*m.
Proof.
  intros bound _ form odd. destruct (Nat.le_gt_cases d (3*m)) as [ok|high];[assumption|].
  exact (False_rect _ (odd c (@high_two m c d bound form high))).
Qed.

Theorem three m b c d :
  b<=2*m ->
  c<=2*b -> (c=2*b \/ c<=b+m) ->
  d<=2*c -> (d=2*c \/ d=c+b \/ d<=c+m \/ d<=2*b) ->
  (forall n,d<>2*n) -> (forall n,d<>3*n) ->
  d<=5*m.
Proof.
  intros bound uc shape_c _ shape_d odd third.
  destruct (Nat.le_gt_cases d (5*m)) as [ok|high];[assumption|].
  destruct (@high_three m b c d bound uc shape_c shape_d high) as [twice|triple].
  - contradiction (odd c twice).
  - contradiction (third b triple).
Qed.

Theorem four m a b c d :
  a<=2*m ->
  b<=2*a -> (b=2*a \/ b<=a+m) ->
  c<=2*b -> (c=2*b \/ c=b+a \/ c<=b+m \/ c<=2*a) ->
  d<=2*c -> (d=2*c \/ d=c+b \/ d=c+a \/ d<=c+m \/ d<=2*b) ->
  (forall n,d<>2*n) -> (forall n,d<>3*n) -> (forall n,d<>5*n) ->
  d<=9*m.
Proof.
  intros bound ub shape_b uc shape_c _ shape_d odd third fifth.
  destruct (Nat.le_gt_cases d (9*m)) as [ok|high];[assumption|].
  destruct (@high_four m a b c d bound ub shape_b uc shape_c shape_d high)
    as [twice|[triple|five]].
  - contradiction (odd c twice).
  - contradiction (third b triple).
  - contradiction (fifth a five).
Qed.

Print Assumptions high_two.
Print Assumptions high_three.
Print Assumptions high_four.
Print Assumptions two.
Print Assumptions three.
Print Assumptions four.
