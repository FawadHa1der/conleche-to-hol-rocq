(** The two occurrences of B(i) are both tested. A failed first
    occurrence short-circuits the dependency under the predicate. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey
  SyncSample ShapeBase DLeafBase DExecLevel.
From Joint Require CrossBase MotiveUnder ShapeCompare DExecCrossMiss.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition test k := Nat.max 8 (4+k).
Definition leaf_cost k c d := test k + (if Bool.eqb c d then 3 else 1).

Lemma at_fibre g k c d n :
  MotiveUnder.conv g n (fibre (index k c)) (tag_type d) =
    if test k <=? n then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof. apply MotiveUnder.family. Qed.

Lemma cell_fee g k c d f :
  MotiveUnder.conv g f (at_index leaf k c) (at_tag leaf d) =
    if leaf_cost k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  assert (le : 8 <= test k) by (unfold test;lia).
  change (MotiveUnder.conv g f (closed (fibre (index k c))) (closed (tag_type d)) =
    if leaf_cost k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel).
  unfold closed,cell,pi,leaf_cost.
  destruct f as [|n];[destruct k;reflexivity|].
  rewrite ShapeCompare.pi_step by (destruct k;reflexivity).
  rewrite at_fibre.
  destruct (Nat.leb_spec (test k) n) as [ok|early].
  2: { destruct (Bool.eqb c d);destruct (Nat.leb_spec (test k + 3) (S n)),(Nat.leb_spec (test k + 1) (S n));try lia;reflexivity. }
  destruct (Bool.eqb c d) eqn:e.
  2: { rewrite (proj2 (Nat.leb_le (test k+1) (S n)) ltac:(lia)). reflexivity. }
  cbn [Syntax.bind]. destruct n as [|[|[|n]]];try lia.
  rewrite ShapeCompare.pi_step by (destruct k;reflexivity).
  rewrite ShapeCompare.pi_step by (destruct k;reflexivity).
  rewrite at_fibre,e.
  destruct (Nat.leb_spec (test k) (S n)),(Nat.leb_spec (test k+3) (S (S (S (S n)))));try lia;reflexivity.
Qed.

Lemma stop_left g x y k c d f :
  MotiveUnder.conv g f (at_index leaf k c) (at_tag (fork x y) d) =
    if 4 <=? f then Accept false else Decline OutOfFuel.
Proof.
  unfold at_tag. rewrite ShapeCompare.fixed_pair. fold (at_tag x d) (at_tag y d).
  change (at_index leaf k c) with (closed (fibre (index k c))).
  unfold closed,cell,pi. destruct f as [|n];[reflexivity|].
  rewrite ShapeCompare.pi_step by (destruct x;reflexivity).
  rewrite DExecCrossMiss.leaf_left. destruct n as [|[|[|n]]];reflexivity.
Qed.

Lemma right_fibre g a k c d f :
  MotiveUnder.conv g f (at_index a k c) (tag_type d) =
  if 2+spine a <=? f then Accept false else Decline OutOfFuel.
Proof.
  destruct a as [|x y].
  - destruct f as [|[|[|[|n]]]];reflexivity.
  - apply DExecCrossMiss.leaf_right.
Qed.

Lemma stop_right g a b k c d f :
  MotiveUnder.conv g f (at_index (fork a b) k c) (at_tag leaf d) =
    if 3 + spine a <=? f then Accept false else Decline OutOfFuel.
Proof.
  unfold at_index. rewrite ShapeCompare.fixed_pair. fold (at_index a k c) (at_index b k c).
  change (at_tag leaf d) with (closed (tag_type d)).
  unfold closed,cell,pi. destruct f as [|n];[reflexivity|].
  rewrite ShapeCompare.pi_step by (destruct a;reflexivity).
  rewrite right_fibre. change (3 + spine a <=? S n) with (2 + spine a <=? n).
  destruct (2 + spine a <=? n);reflexivity.
Qed.

Print Assumptions at_fibre.
Print Assumptions cell_fee.
Print Assumptions stop_left.
Print Assumptions right_fibre.
Print Assumptions stop_right.
