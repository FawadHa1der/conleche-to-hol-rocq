(** Only unchecked inference at a common type is required here.
    Disable argument checking, allowing the last level to run dry. *)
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

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Variable bit : nat -> bool.

Definition unchecked n g := infer_step (checker (S n) e []) (S n) e [] false g.

Lemma unguarded n G t a : typed (compatible bit) G t a ->
  unchecked n (context_of bit G) (body bit t)=Accept (paint bit a).
Proof.
  induction 1 as [G i a slot|G a b t body_ok ih|G a t u b fn ih arg _|G t a b ok ih conv].
  - unfold unchecked,body. cbn [emit infer_step].
    rewrite AtomCost.lookup,slot. cbn [option_map binding_type]. now rewrite AtomView.lift.
  - rewrite AtomProof.lambda. unfold unchecked in *.
    cbn [context_of] in ih. cbn [infer_step]. now rewrite ih.
  - change (unchecked n (context_of bit G) (EApp (body bit t) (body bit u))=Accept (paint bit b)).
    unfold unchecked in *. cbn [infer_step]. rewrite ih. cbn [paint Syntax.bind].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate. now rewrite AtomView.subst.
  - rewrite ih. f_equal. apply AtomProof.paints,conv.
Qed.

Lemma infer_proof n G t a : typed (compatible bit) G t a ->
  infer_method (inference_only (checker (S (S n)) e [])) (context_of bit G) (body bit t)
    =Accept (paint bit a).
Proof. apply unguarded. Qed.

Lemma universe n g a :
  sort_of (inference_only (checker (S (S n)) e [])) g (paint bit a)
    = Accept (univ (shape a)).
Proof.
  unfold sort_of. set (rec := inference_only _).
  assert (eq : infer_method rec g (paint bit a)=Accept (ESort (univ (shape a))))
    by exact (@HorizonBase.sorted e live bit a n false g).
  rewrite eq. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (univ (shape a)))=Accept (ESort (univ (shape a))))
    by (unfold rec;rewrite ShapeCrossMiss.strip;apply CrossBase.whnf_sort,ShapeFrontSort.checked).
  now rewrite w.
Qed.

Lemma last g t :
  infer_step (checker 0 e []) 0 e [] false g (body bit t)=
  AtomPrice.last g (body bit t).
Proof.
  unfold AtomPrice.last. revert g.
  induction t as [i|a t ih|t it u iu];intro g;[reflexivity| |].
  - rewrite AtomProof.lambda. cbn [infer_step]. now rewrite ih.
  - change (body bit (app t u)) with (EApp (body bit t) (body bit u)).
    cbn [infer_step]. now rewrite it.
Qed.

Lemma cost n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  context_of bit G=context_of bit H ->
  core_proof_irrel (inference_only (checker n e [])) n
    (context_of bit G) (body bit t) (body bit u) =
  if AtomPrice.fallback bit a <=? n then Accept (Some true) else Decline OutOfFuel.
Proof.
  intros lt rt ctx.
  rewrite <-(@AtomPrice.cost bit n G H t u a lt rt ctx).
  destruct n as [|[|n]];[reflexivity| |].
  - rewrite (@AtomPrice.low bit G t u a lt). unfold core_proof_irrel,sort_of.
    change (infer_method (inference_only (checker 1 e []))) with
      (infer_step (checker 0 e []) 0 e [] false).
    rewrite last. destruct (AtomPrice.boundary lt) as [yes|no];[rewrite yes|now rewrite no].
    cbn [Syntax.bind]. now rewrite HorizonBase.starved by exact live.
  - unfold core_proof_irrel. rewrite (@infer_proof n G t a lt),(@AtomProof.infer_proof bit n G t a lt).
    cbn [Syntax.bind]. rewrite universe,AtomProof.universe,ctx,
      (@infer_proof n H u a rt),(@AtomProof.infer_proof bit n H u a rt).
    cbn [Syntax.bind]. change (defeq_method (inference_only ?k)) with (defeq_method k).
    pose proof (@HorizonCompare.same e live bit a a (S (S n)) (context_of bit H)) as eq.
    unfold HorizonTag.conv,MotiveUnder.conv in eq. now rewrite eq.
Qed.

End Transport.
Print Assumptions unguarded.
Print Assumptions universe.
Print Assumptions last.
Print Assumptions cost.
