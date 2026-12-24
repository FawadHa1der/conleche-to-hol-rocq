(** Public admission of any closed source term at the designated
    fresh name. Theorem headers also pay for universe normalization. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.
From Joint Require Import Universal.
From Joint Require AtomCheck.

Lemma zero t f :
  level_equiv (S f) (univ t) LZero =
    if right_depth t <=? S f then Accept true else Decline OutOfFuel.
Proof.
  destruct t as [|a b];[reflexivity|].
  unfold level_equiv,normalize_level. rewrite ShapeLevel.clean.
  change (univ (fork a b)) with (LIMax (univ a) (univ b)).
  rewrite ShapeLevel.expand.
  destruct (S (right_depth b) <=? S f) eqn:e;cbn [right_depth];rewrite ?e;reflexivity.
Qed.

Section Labels.
Variable bit : nat -> bool.
Definition body t := emit (label_type bit) t.
Definition request s t a := submit s BodyChecks.fresh [] (paint bit a) (body t).
Definition put s t a := entry s BodyChecks.fresh [] (paint bit a) (body t)::ds.
Definition floor s a :=
  match s with theorem => Nat.max 2 (right_depth (shape a)) | _ => 2 end.

Lemma read_header a : read [] 0 (paint bit a) = Some (read_tree (tag bit) a).
Proof.
  rewrite <-(@AtomView.view bit a (label_type bit) (fun i => eq_refl)).
  apply etch_read,DLeafMachine.labels.
Qed.

Lemma read_body t : Arrows.scoped 0 t -> read [] 0 (body t) = Some (labelled (tag bit) t).
Proof. intro sc. exact (emit_read (DLeafMachine.labels bit 0) sc). Qed.

Lemma sort_head a n :
  whnf (S n) ds [] empty_context (ESort (univ (shape a))) = Accept (ESort (univ (shape a))).
Proof. apply CrossBase.whnf_sort,ShapeFrontSort.checked. Qed.

Lemma check_head a f :
  check_header f ds BodyChecks.fresh [] (paint bit a) =
    if 2 <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_header. rewrite (GateAdmit.scope_of_read (read_header a)),AtomCheck.header.
  destruct f as [|[|n]];[reflexivity|reflexivity|].
  cbn [Nat.leb Syntax.bind]. now rewrite sort_head.
Qed.

Lemma check_prop a f :
  check_proposition f ds [] (paint bit a) =
    if floor theorem a <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition,floor. rewrite AtomCheck.header.
  destruct f as [|[|n]].
  - destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) 0);[lia|reflexivity].
  - destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) 1);[lia|reflexivity].
  - cbn [Nat.leb Syntax.bind]. rewrite sort_head. cbn [Syntax.bind]. rewrite zero.
    destruct (Nat.leb_spec (right_depth (shape a)) (S (S n))),
      (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) (S (S n)));try lia;reflexivity.
Qed.

Lemma submit_value s t a f : s<>assumption -> Arrows.scoped 0 t ->
  admit f ds (request s t a) =
  if floor s a <=? f then
    (_ <- check f ds [] empty_context (body t) (paint bit a) ;; Accept (put s t a))
  else Decline OutOfFuel.
Proof.
  intros val sc. pose proof (GateAdmit.scope_of_read (read_body sc)) as valid.
  destruct s;[contradiction| | |];unfold request,submit,admit,checked_constant;
    rewrite !check_head,valid.
  all: try rewrite check_prop.
  all: unfold floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) f);try lia;reflexivity.
Qed.

Definition budget s t a := Nat.max (floor s a) (AtomCheck.price bit (analyze bit [] t) a).

Theorem public s t a f : s<>assumption -> Arrows.scoped 0 t ->
  admit f ds (request s t a) =
  if budget s t a <=? f then
    (_ <- AtomCheck.decision bit (analyze bit [] t) a ;; Accept (put s t a))
  else Decline OutOfFuel.
Proof.
  intros val sc. rewrite (@submit_value s t a f val sc).
  change empty_context with (context_of bit []). unfold body. rewrite AtomCheck.public.
  unfold budget. destruct (Nat.leb_spec (floor s a) f),
    (Nat.leb_spec (AtomCheck.price bit (analyze bit [] t) a) f),
    (Nat.leb_spec (Nat.max (floor s a) (AtomCheck.price bit (analyze bit [] t) a)) f);
    try lia;reflexivity.
Qed.

End Labels.

Print Assumptions zero.
Print Assumptions read_header.
Print Assumptions read_body.
Print Assumptions sort_head.
Print Assumptions check_head.
Print Assumptions check_prop.
Print Assumptions submit_value.
Print Assumptions public.
