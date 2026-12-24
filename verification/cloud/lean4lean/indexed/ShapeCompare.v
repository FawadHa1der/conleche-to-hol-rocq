(** Comparing a product tree over a computed index to the corresponding
    tree over a constructor index. A disagreement stops at the leftmost
    leaf. On agreement all subtrees count, using the same budget. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl LimitGate BodyChecks TwinStep SwitchKey
  SyncSample ShapeBase.
From Joint Require CrossBase MotiveUnder.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma fixed_at t x p : ty t (fun _ => x) p = fixed t x.
Proof.
  unfold fixed. revert p. induction t as [|a ia b ib];intro p;[reflexivity|].
  cbn [ty]. rewrite ia, (ib (S p)), (ib 1). reflexivity.
Qed.

Lemma fixed_pair a b x :
  fixed (fork a b) x = EPi NameAnon BDefault (fixed a x) (fixed b x).
Proof.
  unfold fixed at 1. cbn [ty]. rewrite (fixed_at b x 1). reflexivity.
Qed.

Lemma different t k c d : expr_eqb (at_index t k c) (at_tag t d) = false.
Proof.
  unfold at_index,at_tag. induction t as [|a ia b ib].
  - destruct k; reflexivity.
  - rewrite !fixed_pair. cbn [expr_eqb]. now rewrite ia.
Qed.

Lemma alpha_off t k c d : core_alpha_eq (at_index t k c) (at_tag t d) = false.
Proof.
  unfold core_alpha_eq. destruct (core_alpha 256 _ _) as [[|] rem] eqn:h;[|reflexivity].
  apply core_alpha_sound in h. rewrite different in h. discriminate.
Qed.

Lemma pi_step g n A B C D :
  core_alpha_eq (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) = false ->
  MotiveUnder.conv g (S n) (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) =
  (ok <- MotiveUnder.conv g n A C ;;
    if ok then MotiveUnder.conv (push_binding g A None) n B D else Accept false).
Proof.
  intro ne. unfold MotiveUnder.conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step, core_quick. rewrite ne.
  generalize (checker n ds []). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g A C) as [[|]| |];try reflexivity.
  destruct (defeq_method rec (push_binding g A None) B D);reflexivity.
Qed.

Theorem compare g t k c d f :
  MotiveUnder.conv g f (at_index t k c) (at_tag t d) =
    if Nat.max 8 (4+k) + (if Bool.eqb c d then depth t else left_depth t) <=? f
    then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  revert f g. induction t as [|a ia b ib];intros f g.
  - cbn [depth left_depth]. replace (if Bool.eqb c d then 0 else 0) with 0
      by (destruct (Bool.eqb c d);reflexivity).
    rewrite Nat.add_0_r. apply MotiveUnder.family.
  - destruct f as [|n];[reflexivity|].
    pose proof (alpha_off (fork a b) k c d) as ne.
    unfold at_index,at_tag in ne,ia,ib |- *.
    rewrite !fixed_pair in ne |- *. rewrite pi_step by exact ne.
    rewrite ia,ib. cbn [depth left_depth]. set (m := Nat.max 8 (4+k)).
    destruct (Bool.eqb c d).
    + destruct (Nat.leb_spec (m + depth a) n), (Nat.leb_spec (m + depth b) n),
        (Nat.leb_spec (m + S (Nat.max (depth a) (depth b))) (S n));try lia;reflexivity.
    + destruct (Nat.leb_spec (m + left_depth a) n),
        (Nat.leb_spec (m + S (left_depth a)) (S n));try lia;reflexivity.
Qed.

Theorem product g t k c d f :
  MotiveUnder.conv g f (at_index (fork t t) k c) (statement t d) =
    if cmp_cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  change (statement t d) with (at_tag (fork t t) d).
  rewrite compare. unfold cmp_cost. cbn [depth left_depth]. rewrite Nat.max_id.
  destruct (Bool.eqb c d);rewrite Nat.add_succ_r;reflexivity.
Qed.

Lemma pi_quick g n rec A B C D :
  core_quick rec n g (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D)
    <> Accept None.
Proof.
  unfold core_quick. destruct (core_alpha_eq _ _);[discriminate|].
  destruct (defeq_method rec g A C) as [[|]| |];try discriminate.
  destruct (defeq_method rec (push_binding g A None) B D);discriminate.
Qed.

Theorem quick g t k c d n :
  core_quick (inference_only (checker n ds [])) n g
    (at_index (fork t t) k c) (statement t d) =
  if cmp_cost t k c d <=? S n then Accept (Some (Bool.eqb c d)) else Decline OutOfFuel.
Proof.
  pose proof (product g t k c d (S n)) as step.
  unfold MotiveUnder.conv in step. rewrite CrossBase.head_step_eq in step.
  unfold defeq_step in step. cbv zeta in step.
  destruct (core_quick _ _ _ _ _) as [[y|]| |] eqn:q;
    destruct (cmp_cost t k c d <=? S n) eqn:qr;try discriminate;try reflexivity.
  all: try (injection step as ->;reflexivity).
  all: exfalso; exact (@pi_quick g n (inference_only (checker n ds []))
          (at_index t k c) (ty t (fun _ => fibre (index k c)) 1)
          (at_tag t d) (ty t (fun _ => tag_type d) 1) q).
Qed.

Print Assumptions fixed_at.
Print Assumptions fixed_pair.
Print Assumptions different.
Print Assumptions alpha_off.
Print Assumptions pi_step.
Print Assumptions compare.
Print Assumptions product.
Print Assumptions pi_quick.
Print Assumptions quick.
