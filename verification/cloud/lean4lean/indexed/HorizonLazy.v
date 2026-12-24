(** A failed alpha check on these rigid pairs makes no delta
    progress, whether or not the Nat primitives are installed. *)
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

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Definition prod a b := EPi NameAnon BDefault a b.

Lemma rigid_tag b : core_delta_info e (tag_type b)=None.
Proof.
  unfold core_delta_info,tag_type. cbn [core_spine fst]. now rewrite live.
Qed.
Lemma unfold_tag b : core_unfold e [] (tag_type b)=Accept None.
Proof.
  unfold tag_type,core_unfold,get_constant. cbn [core_spine]. now rewrite live.
Qed.
Lemma eta rec g x b : core_structure_eta rec e g x (tag_type b)=Accept false.
Proof.
  unfold core_structure_eta,tag_type,core_constructor. cbn [core_spine]. now rewrite live.
Qed.

Inductive pair : expr -> expr -> Prop :=
| left c a b : pair (tag_type c) (prod a b)
| right a b c : pair (prod a b) (tag_type c)
| different c : pair (tag_type c) (tag_type (negb c))
| indices : pair (EBVar 0) (EBVar 1)
| reverse : pair (EBVar 1) (EBVar 0).

Lemma stuck rec g x y n k : pair x y ->
  core_lazy_delta (S k) rec n e [] g x y = Accept (ConversionStuck x y).
Proof.
  intro p. destruct p;try destruct c.
  all: cbn [core_lazy_delta];unfold core_offset,core_delta_congruent,
    core_opposite_projection,core_delta_sides;
    rewrite ?rigid_tag,?unfold_tag;destruct (core_nat_ready e);reflexivity.
Qed.

End Transport.

Print Assumptions rigid_tag.
Print Assumptions unfold_tag.
Print Assumptions eta.
Print Assumptions stuck.
