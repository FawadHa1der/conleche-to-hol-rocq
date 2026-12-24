(** All comparisons of painted types are invariant under arbitrary
    environment changes that preserve the B lookup. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.
From Joint Require HorizonReverse.

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Lemma pi_step g n A B C D :
  core_alpha_eq (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) = false ->
  HorizonTag.conv e g (S n) (EPi NameAnon BDefault A B) (EPi NameAnon BDefault C D) =
  (ok <- HorizonTag.conv e g n A C ;;
    if ok then HorizonTag.conv e (push_binding g A None) n B D else Accept false).
Proof.
  intro ne. unfold HorizonTag.conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step, core_quick. rewrite ne.
  generalize (checker n e []). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g A C) as [[|]| |];try reflexivity.
  destruct (defeq_method rec (push_binding g A None) B D);reflexivity.
Qed.


Variable bit : nat -> bool.

Lemma same a b f g :
  HorizonTag.conv e g f (paint bit a) (paint bit b) =
  MotiveUnder.conv g f (paint bit a) (paint bit b).
Proof.
  revert b f g. induction a as [i|x ix y iy];intros [j|u v] f g.
  - cbn [paint]. rewrite AtomMiss.opposite. destruct (bit i),(bit j).
    + destruct f;reflexivity.
    + exact (@HorizonTag.mismatch e live f g true).
    + exact (@HorizonTag.mismatch e live f g false).
    + destruct f;reflexivity.
  - change (paint bit (leaf i)) with (tag_type (bit i)).
    rewrite AtomMiss.leaf_left. exact (@HorizonTag.cross e live f g (bit i) _ _).
  - change (paint bit (leaf j)) with (tag_type (bit j)).
    rewrite AtomMiss.leaf_right. now apply HorizonReverse.leaf_right.
  - destruct f as [|n];[reflexivity|]. cbn [paint].
    destruct (core_alpha_eq (EPi NameAnon BDefault (paint bit x) (paint bit y))
      (EPi NameAnon BDefault (paint bit u) (paint bit v))) eqn:q.
    + unfold HorizonTag.conv,MotiveUnder.conv. now rewrite !CrossBase.defeq_alpha by exact q.
    + rewrite pi_step,ShapeCompare.pi_step by exact q. now rewrite ix,iy.
Qed.

Lemma conversion a b f g :
  defeq f e [] g (paint bit a) (paint bit b) =
  defeq f ds [] g (paint bit a) (paint bit b).
Proof.
  destruct f;[reflexivity|]. unfold defeq. rewrite !HorizonBase.supported. apply same.
Qed.

End Transport.
Print Assumptions pi_step.
Print Assumptions same.
Print Assumptions conversion.
