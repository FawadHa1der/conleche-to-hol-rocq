(** At a common type the raw comparison takes the same route as
    AtomRaw. The context agreement is literal after painting. *)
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
From Joint Require HorizonCompare.
From Joint Require HorizonInfer.
From Joint Require Import AtomPrice.
From Joint Require HorizonProof.
Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Variable bit : nat -> bool.
Lemma supported t : core_supported e (body bit t)=true.
Proof.
  induction t as [i|a t ih|x ix y iy];[reflexivity| |].
  - rewrite AtomProof.lambda. cbn [core_supported]. now rewrite HorizonBase.supported,ih.
  - change (core_supported e (body bit x) && core_supported e (body bit y) =true).
    now rewrite ix,iy.
Qed.

Definition via n G t u :=
  let g:=context_of bit G in
  let x:=body bit t in let y:=body bit u in
  let rec:=inference_only (checker n e []) in
  core_quick rec n g x y = (if core_alpha_eq x y then Accept (Some true) else Accept None) /\
  core_true_shortcut rec e g x y = Accept false.

Lemma ordinary n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H ->
  via n G t u ->
  price bit t u a =
    (if core_alpha_eq (body bit t) (body bit u) then 1 else S (fallback bit a)) ->
  HorizonTag.conv e (context_of bit G) (S n) (body bit t) (body bit u)=gate (price bit t u a) (S n).
Proof.
  intros left right ctx [quick sh] bill. rewrite bill.
  unfold HorizonTag.conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  rewrite quick. destruct (core_alpha_eq _ _);[reflexivity|]. cbn [Syntax.bind].
  rewrite sh. cbn [Syntax.bind]. rewrite (@HorizonProof.cost e live bit n G H t u a left right ctx).
  unfold gate. change (S ?k <=? S n) with (k <=? n).
  destruct (fallback bit a <=? n);reflexivity.
Qed.

Theorem exact_cost G H t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H ->
  HorizonTag.conv e (context_of bit G) f (body bit t) (body bit u)=gate (price bit t u a) f.
Proof.
  revert G H u a f. induction t as [i|x t ih|fn ih y jh];intros G H u a f left right ctx;
    destruct f as [|n];try (unfold gate;rewrite (proj2 (Nat.leb_gt _ _) (AtomRaw.positive bit _ _ _));reflexivity).
  - apply (@ordinary n G H _ _ a left right ctx);[destruct u;split;reflexivity|reflexivity].
  - destruct u as [i|z u|fn v].
    + apply (@ordinary n G H _ _ a left right ctx);[split;reflexivity|reflexivity].
    + destruct a as [i|a b].
      * pose proof (DLeafDecide.computes left) as bad. cbn [DLeafDecide.synth classify] in bad.
        destruct (DLeafDecide.synth _ _ _);discriminate.
      * destruct (@AtomCongruence.unpack bit G x t a b left) as [dx bt].
        destruct (@AtomCongruence.unpack bit H z u a b right) as [dz bu].
        assert (same : context_of bit (x::G)=context_of bit (z::H)).
        { cbn [context_of]. now rewrite dx,dz,ctx. }
        pose proof (ih _ _ _ _ n bt bu same) as rest.
        cbn [context_of] in rest. rewrite dx in rest.
        cbn [price]. rewrite !AtomProof.lambda,dx,dz.
        pose proof (AtomCompare.compare bit a a n (context_of bit G)) as dom.
        pose proof (@HorizonCompare.same e live bit a a n (context_of bit G)) as lhs.
        unfold MotiveUnder.conv,HorizonTag.conv in *. rewrite CrossBase.head_step_eq.
        unfold defeq_step,core_quick. cbv zeta.
        destruct (core_alpha_eq _ _);[reflexivity|].
        change (defeq_method (inference_only ?k)) with (defeq_method k).
        rewrite lhs,dom,rest,(proj2 (AtomCompare.agrees bit a a) eq_refl).
        unfold gate. change (S ?k <=? S n) with (k <=? n).
        destruct (Nat.leb_spec (AtomCompare.bill bit a a) n),
          (Nat.leb_spec (price bit t u b) n),
          (Nat.leb_spec (Nat.max (AtomCompare.bill bit a a) (price bit t u b)) n);try lia;reflexivity.
    + apply (@ordinary n G H _ _ a left right ctx);[split;reflexivity|reflexivity].
  - apply (@ordinary n G H _ _ a left right ctx);[destruct u;split;reflexivity|reflexivity].
Qed.

Theorem public G t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) G u a ->
  defeq f e [] (context_of bit G) (body bit t) (body bit u) = gate (price bit t u a) f.
Proof.
  intros lt rt. rewrite <-(@exact_cost G G t u a f lt rt eq_refl).
  destruct f;[reflexivity|]. unfold defeq. now rewrite !supported.
Qed.

End Transport.

Print Assumptions supported.
Print Assumptions ordinary.
Print Assumptions exact_cost.
Print Assumptions public.
