(** At a common type, raw comparison first tries the bounded
    syntactic shortcut. Two lambdas instead can move to an
    extended context. Other pairs use proof irrelevance. *)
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

Section Labels.
Variable bit : nat -> bool.

Lemma irrelevant n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H ->
  depth (shape a)<=n ->
  core_proof_irrel (inference_only (checker (S (S n)) ds [])) (S (S n))
    (context_of bit G) (body bit t) (body bit u) = Accept (Some true).
Proof.
  intros left right ctx le.
  unfold core_proof_irrel. rewrite (@AtomProof.infer_proof bit n G t a left).
  cbn [Syntax.bind]. rewrite AtomProof.universe. cbn [Syntax.bind]. rewrite AtomAdmit.zero.
  pose proof (proj2 (ShapeBase.extremes (shape a))) as r.
  rewrite (proj2 (Nat.leb_le (right_depth (shape a)) (S (S n))) ltac:(lia)).
  cbn [Syntax.bind]. rewrite ctx,(@AtomProof.infer_proof bit n H u a right). cbn [Syntax.bind].
  pose proof (@AtomProof.reflexive bit a (S (S n)) (context_of bit H) ltac:(lia)) as eq.
  unfold MotiveUnder.conv in eq.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  now rewrite eq.
Qed.

Definition via n G t u :=
  let g:=context_of bit G in
  let x:=body bit t in let y:=body bit u in
  let rec:=inference_only (checker n ds []) in
  core_quick rec n g x y = (if core_alpha_eq x y then Accept (Some true) else Accept None) /\
  core_true_shortcut rec ds g x y = Accept false.

Lemma skip n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H -> depth (shape a)<=n ->
  via (S (S n)) G t u ->
  MotiveUnder.conv (context_of bit G) (S (S (S n))) (body bit t) (body bit u)=Accept true.
Proof.
  intros left right ctx le [quick sh].
  unfold MotiveUnder.conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  rewrite quick. destruct (core_alpha_eq _ _);[reflexivity|]. cbn [Syntax.bind].
  rewrite sh. cbn [Syntax.bind]. now rewrite (@irrelevant n G H t u a left right ctx le).
Qed.

Lemma unpack G x t a b :
  typed (compatible bit) G (Arrows.lam x t) (arr a b) ->
  paint bit x=paint bit a /\ typed (compatible bit) (x::G) t b.
Proof.
  intro ok. pose proof (DLeafDecide.computes ok) as e.
  cbn [DLeafDecide.synth classify] in e.
  destruct (DLeafDecide.synth bit (x::G) t) eqn:body;[|discriminate].
  injection e as d c. split;[apply AtomProof.paints,d|].
  apply AtomProof.of_synth. now rewrite body,c.
Qed.

Theorem equal G H t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H -> 3+depth (shape a)<=f ->
  MotiveUnder.conv (context_of bit G) f (body bit t) (body bit u)=Accept true.
Proof.
  revert G H u a f. induction t as [i|x t ih|fn ih y jh];intros G H u a f left right ctx le;
    destruct f as [|[|[|n]]];try lia.
  - apply (@skip n G H _ _ a left right ctx ltac:(lia)). destruct u;split;reflexivity.
  - destruct u as [i|y u|fn v].
    + apply (@skip n G H _ _ a left right ctx ltac:(lia)). split;reflexivity.
    + destruct a as [i|a b].
      * pose proof (DLeafDecide.computes left) as bad. cbn [DLeafDecide.synth classify] in bad.
        destruct (DLeafDecide.synth _ _ _);discriminate.
      * destruct (@unpack G x t a b left) as [dx bt].
        destruct (@unpack H y u a b right) as [dy bu].
        assert (same : context_of bit (x::G)=context_of bit (y::H)).
        { cbn [context_of]. now rewrite dx,dy,ctx. }
        cbn [depth shape] in le.
        pose proof (ih _ _ _ _ (S (S n)) bt bu same ltac:(lia)) as rest.
        cbn [context_of] in rest. rewrite dx in rest.
        rewrite !AtomProof.lambda,dx,dy.
        pose proof (@AtomProof.reflexive bit a (S (S n)) (context_of bit G) ltac:(lia)) as dom.
        unfold MotiveUnder.conv in *. rewrite CrossBase.head_step_eq.
        unfold defeq_step,core_quick. cbv zeta.
        destruct (core_alpha_eq _ _);[reflexivity|].
        change (defeq_method (inference_only ?k)) with (defeq_method k).
        now rewrite dom,rest.
    + apply (@skip n G H _ _ a left right ctx ltac:(lia)). split;reflexivity.
  - apply (@skip n G H _ _ a left right ctx ltac:(lia)). destruct u;split;reflexivity.
Qed.

End Labels.
Print Assumptions irrelevant.
Print Assumptions skip.
Print Assumptions unpack.
Print Assumptions equal.
