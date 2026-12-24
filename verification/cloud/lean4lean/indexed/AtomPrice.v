(** Exact fuel for raw comparison at a shared type. *)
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
From Joint Require AtomCheck.
From Joint Require Import Universal AtomAdmit.
From Joint Require AtomBridge.
From Joint Require AtomProof.
From Joint Require AtomCongruence.

From Joint Require AtomEquality.
Section Labels.
Variable bit : nat -> bool.

Definition fallback a :=
  Nat.max 2 (Nat.max (right_depth (shape a)) (AtomCompare.bill bit a a)).

Fixpoint price (t u:tm Arrows.tree) (a:Arrows.tree) {struct t} : nat :=
  if core_alpha_eq (body bit t) (body bit u) then 1 else
  match t,u,a with
  | Arrows.lam _ v,Arrows.lam _ w,arr x y =>
      S (Nat.max (AtomCompare.bill bit x x) (price v w y))
  | _,_,_ => S (fallback a)
  end.

Definition gate (bound f:nat) : result bool :=
  if bound <=? f then Accept true else Decline OutOfFuel.

(** When checks are disabled the last layer can still read a slot
    or pass a lambda, but an application needs another WHNF call. *)
Definition last g := infer_step (checker 0 ds []) 0 ds [] false g.

Lemma boundary G t a : typed (compatible bit) G t a ->
  last (context_of bit G) (body bit t)=Accept (paint bit a) \/
  last (context_of bit G) (body bit t)=Decline OutOfFuel.
Proof.
  induction 1 as [G i a slot|G a b t ok ih|G a t u b fn ih arg _|G t a b ok ih conv].
  - left. unfold last,body. cbn [emit infer_step].
    rewrite AtomCost.lookup,slot. cbn [option_map binding_type]. now rewrite AtomView.lift.
  - rewrite AtomProof.lambda. unfold last in *. cbn [context_of] in ih. cbn [infer_step].
    destruct ih as [yes|no];[left;now rewrite yes|right;now rewrite no].
  - right.
    change (last (context_of bit G) (EApp (body bit t) (body bit u))=Decline OutOfFuel).
    unfold last in *. cbn [infer_step]. destruct ih as [yes|no];[now rewrite yes|now rewrite no].
  - rewrite <-(@AtomProof.paints bit a b conv). exact ih.
Qed.

Lemma boundary_sort g a : last g (paint bit a)=Decline OutOfFuel.
Proof.
  induction a as [i|a ia b ib];[destruct (bit i) eqn:d;cbn [paint];rewrite d;reflexivity|].
  unfold last in *. cbn [paint infer_step]. now rewrite ia.
Qed.

Lemma low G t u a : typed (compatible bit) G t a ->
  core_proof_irrel (inference_only (checker 1 ds [])) 1 (context_of bit G)
    (body bit t) (body bit u) = Decline OutOfFuel.
Proof.
  intro ok. unfold core_proof_irrel,sort_of.
  change (infer_method (inference_only (checker 1 ds []))) with last.
  destruct (boundary ok) as [yes|no];[rewrite yes;cbn [Syntax.bind];now rewrite boundary_sort|now rewrite no].
Qed.

Lemma cost n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H ->
  core_proof_irrel (inference_only (checker n ds [])) n
    (context_of bit G) (body bit t) (body bit u) =
  if fallback a <=? n then Accept (Some true) else Decline OutOfFuel.
Proof.
  intros left right ctx. destruct n as [|[|n]].
  - destruct (Nat.leb_spec (fallback a) 0);[unfold fallback in *;lia|reflexivity].
  - destruct (Nat.leb_spec (fallback a) 1);[unfold fallback in *;lia|apply (low u left)].
  - unfold core_proof_irrel. rewrite (@AtomProof.infer_proof bit n G t a left).
    cbn [Syntax.bind]. rewrite AtomProof.universe. cbn [Syntax.bind]. rewrite AtomAdmit.zero.
    unfold fallback.
    destruct (Nat.leb_spec (right_depth (shape a)) (S (S n)));
      [|destruct (Nat.leb_spec (Nat.max 2 (Nat.max (right_depth (shape a)) (AtomCompare.bill bit a a))) (S (S n)));[lia|reflexivity]].
    cbn [Syntax.bind]. rewrite ctx,(@AtomProof.infer_proof bit n H u a right). cbn [Syntax.bind].
    change (defeq_method (inference_only ?k)) with (defeq_method k).
    pose proof (AtomCompare.compare bit a a (S (S n)) (context_of bit H)) as same.
    unfold MotiveUnder.conv in same. rewrite same.
    rewrite (proj2 (AtomCompare.agrees bit a a) eq_refl).
    destruct (Nat.leb_spec (AtomCompare.bill bit a a) (S (S n))),
      (Nat.leb_spec (Nat.max 2 (Nat.max (right_depth (shape a)) (AtomCompare.bill bit a a))) (S (S n)));try lia;reflexivity.
Qed.

End Labels.

Print Assumptions boundary.
Print Assumptions boundary_sort.
Print Assumptions low.
Print Assumptions cost.
