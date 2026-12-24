(** The product traversal visits the left subtree and enters the right
    subtree only after agreement. The first structural difference
    triggers an asymmetric sort test, before any deeper index check. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey
  SyncSample ShapeBase DLeafBase DExecLevel.
From Joint Require CrossBase MotiveUnder ShapeCompare DExecLevel DExecFrontSort.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require DExecCell.

Fixpoint same t u c d :=
  match t,u with
  | leaf,leaf => Bool.eqb c d
  | fork a b,fork x y => same a x c d && same b y c d
  | _,_ => false
  end.

Fixpoint fee t u k c d :=
  match t,u with
  | leaf,leaf => DExecCell.leaf_cost k c d
  | leaf,fork _ _ => 4
  | fork a _,leaf => 3 + spine a
  | fork a b,fork x y =>
      S (if same a x c d then Nat.max (fee a x k c d) (fee b y k c d)
         else fee a x k c d)
  end.

Lemma agreement t u c d : same t u c d = true <-> t = u /\ c = d.
Proof.
  revert u. induction t as [|a l b r];intros [|x y];cbn [same].
  - rewrite Bool.eqb_true_iff. tauto.
  - intuition discriminate.
  - intuition discriminate.
  - rewrite andb_true_iff,l,r. split.
    + intros [[-> ->] [-> _]]. auto.
    + intros [eq ->]. injection eq as -> ->. auto.
Qed.

Lemma different t u k c d : expr_eqb (at_index t k c) (at_tag u d) = false.
Proof.
  unfold at_index,at_tag. revert u. induction t as [|a ia b ib];intros [|x y].
  - destruct k; reflexivity.
  - destruct x;reflexivity.
  - destruct a;reflexivity.
  - rewrite !ShapeCompare.fixed_pair. cbn [expr_eqb]. now rewrite ia.
Qed.

Lemma alpha_off t u k c d : core_alpha_eq (at_index t k c) (at_tag u d) = false.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:h;[|reflexivity].
  apply core_alpha_sound in h. rewrite different in h. discriminate.
Qed.

Lemma bound t u k c d : 3 <= fee t u k c d.
Proof.
  revert u. induction t as [|a ia b ib];intros [|x y];cbn [fee];unfold DExecCell.leaf_cost,DExecCell.test;try lia.
  specialize (ia x). destruct (same a x c d);lia.
Qed.

Theorem compare g t u k c d f :
  MotiveUnder.conv g f (at_index t k c) (at_tag u d) =
    if fee t u k c d <=? f then Accept (same t u c d) else Decline OutOfFuel.
Proof.
  revert f g u. induction t as [|a ia b ib];intros f g [|x y].
  - apply DExecCell.cell_fee.
  - apply DExecCell.stop_left.
  - apply DExecCell.stop_right.
  - destruct f as [|n];[reflexivity|].
    pose proof (alpha_off (fork a b) (fork x y) k c d) as ne.
    unfold at_index,at_tag in ne,ia,ib |- *.
    rewrite !ShapeCompare.fixed_pair in ne |- *. rewrite ShapeCompare.pi_step by exact ne.
    rewrite ia,ib. cbn [fee same].
    destruct (same a x c d).
    + destruct (Nat.leb_spec (fee a x k c d) n), (Nat.leb_spec (fee b y k c d) n),
        (Nat.leb_spec (S (Nat.max (fee a x k c d) (fee b y k c d))) (S n));try lia;reflexivity.
    + destruct (Nat.leb_spec (fee a x k c d) n),
        (Nat.leb_spec (S (fee a x k c d)) (S n));try lia;reflexivity.
Qed.

Theorem product g t u k c d f :
  MotiveUnder.conv g f (at_index (fork t t) k c) (statement u d) =
    if S (fee t u k c d) <=? f then Accept (same t u c d) else Decline OutOfFuel.
Proof.
  change (statement u d) with (at_tag (fork u u) d).
  rewrite compare. cbn [fee same]. rewrite Nat.max_id.
  destruct (same t u c d);reflexivity.
Qed.

Theorem quick g t u k c d n :
  core_quick (inference_only (checker n ds [])) n g
    (at_index (fork t t) k c) (statement u d) =
  if S (fee t u k c d) <=? S n then Accept (Some (same t u c d)) else Decline OutOfFuel.
Proof.
  pose proof (product g t u k c d (S n)) as step.
  unfold MotiveUnder.conv in step. rewrite CrossBase.head_step_eq in step.
  unfold defeq_step in step. cbv zeta in step.
  destruct (core_quick _ _ _ _ _) as [[y|]| |] eqn:q;
    destruct (S (fee t u k c d) <=? S n) eqn:qr;try discriminate;try reflexivity.
  all: try (injection step as ->;reflexivity).
  all: exfalso; exact (@ShapeCompare.pi_quick g n (inference_only (checker n ds []))
          (at_index t k c) (ty t (fun _ => closed (fibre (index k c))) 1)
          (at_tag u d) (ty u (fun _ => closed (tag_type d)) 1) q).
Qed.

Print Assumptions agreement.
Print Assumptions different.
Print Assumptions alpha_off.
Print Assumptions bound.
Print Assumptions compare.
Print Assumptions product.
Print Assumptions quick.
