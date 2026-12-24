(** Unchecked inference in the proof-irrelevance path for the original
    bottom translation. Neither the annotation trees nor the
    program syntax contain a global reference. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma support env t : core_supported env (body t)=true.
Proof.
  induction t as [i|a t ih|x ix y iy];[reflexivity| |].
  - rewrite BottomView.lambda. cbn [core_supported]. now rewrite BottomView.supported,ih.
  - change (core_supported env (body x) && core_supported env (body y)=true).
    now rewrite ix,iy.
Qed.

Lemma slot G i a : nth_error G i=Some a ->
  nth_error (bound_context (ctx G)) i=Some (Build_binding (paint a) None).
Proof.
  revert i. induction G as [|x G ih];intros [|i] h;try discriminate.
  - now injection h as ->.
  - now apply ih.
Qed.

Lemma unpack G x t a b :
  typed (compatible bit) G (Arrows.lam x t) (arr a b) ->
  paint x=paint a /\ typed (compatible bit) (x::G) t b.
Proof.
  intro ok. pose proof (DLeafDecide.computes ok) as e.
  cbn [DLeafDecide.synth classify] in e.
  destruct (DLeafDecide.synth bit (x::G) t) as [out|] eqn:rest;[|discriminate].
  injection e as dom cod. split;[apply BottomView.paints,dom|].
  destruct (@DLeafDecide.witness bit (x::G) t out rest) as [u [der type_eq]].
  eapply changeT;[exact der|]. unfold compatible. now rewrite type_eq,cod.
Qed.

Section Environment.
Variable env : environment.

Definition bare n g := infer_step (checker n env []) n env [] false g.

Lemma unguarded n G t a : typed (compatible bit) G t a ->
  bare (S n) (ctx G) (body t)=Accept (paint a).
Proof.
  induction 1 as [G i a found|G a b t ok ih|G a t u b fn ih arg _|G t a b ok ih conv].
  - unfold bare,body. cbn [emit infer_step].
    rewrite (@slot G i a found). cbn [binding_type]. now rewrite BottomView.lift.
  - rewrite BottomView.lambda. unfold bare in *. cbn [ctx] in ih. cbn [infer_step]. now rewrite ih.
  - change (bare (S n) (ctx G) (EApp (body t) (body u))=Accept (paint b)).
    unfold bare in *. cbn [infer_step]. rewrite ih. cbn [paint Syntax.bind].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate. now rewrite BottomView.subst.
  - rewrite ih. f_equal. apply BottomView.paints,conv.
Qed.

Lemma unchecked n G t a : typed (compatible bit) G t a ->
  infer_method (inference_only (checker (S (S n)) env [])) (ctx G) (body t)=Accept (paint a).
Proof. apply unguarded. Qed.

Lemma universe n g a :
  sort_of (inference_only (checker (S (S n)) env [])) g (paint a)=Accept (rank a).
Proof.
  unfold sort_of. set (rec := inference_only _).
  assert (eq : infer_method rec g (paint a)=Accept (ESort (rank a)))
    by exact (@BottomView.sorted env a n false g).
  rewrite eq. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (rank a))=Accept (ESort (rank a)))
    by exact (@CrossBase.whnf_sort (S n) env [] g _ (BottomLevel.checked a)).
  now rewrite w.
Qed.

(** Reading a variable can succeed at the final layer, even with
    a stack of lambdas. An application needs another WHNF call. *)
Lemma boundary G t a : typed (compatible bit) G t a ->
  bare 0 (ctx G) (body t)=Accept (paint a) \/
  bare 0 (ctx G) (body t)=Decline OutOfFuel.
Proof.
  induction 1 as [G i a found|G a b t ok ih|G a t u b fn ih arg _|G t a b ok ih conv].
  - left. unfold bare,body. cbn [emit infer_step].
    rewrite (@slot G i a found). cbn [binding_type]. now rewrite BottomView.lift.
  - rewrite BottomView.lambda. unfold bare in *. cbn [ctx] in ih. cbn [infer_step].
    destruct ih as [yes|no];[left;now rewrite yes|right;now rewrite no].
  - right. change (bare 0 (ctx G) (EApp (body t) (body u))=Decline OutOfFuel).
    unfold bare in *. cbn [infer_step]. destruct ih as [yes|no];[now rewrite yes|now rewrite no].
  - rewrite <-(@BottomView.paints a b conv). exact ih.
Qed.

Lemma low G t u a : typed (compatible bit) G t a ->
  core_proof_irrel (inference_only (checker 1 env [])) 1 (ctx G) (body t) (body u)
    = Decline OutOfFuel.
Proof.
  intro ok. unfold core_proof_irrel,sort_of.
  change (infer_method (inference_only (checker 1 env []))) with (bare 0).
  destruct (boundary ok) as [yes|no];[|now rewrite no].
  rewrite yes. cbn [Syntax.bind]. unfold bare. now rewrite BottomView.starved.
Qed.

End Environment.

Print Assumptions support.
Print Assumptions slot.
Print Assumptions unpack.
Print Assumptions unguarded.
Print Assumptions unchecked.
Print Assumptions universe.
Print Assumptions boundary.
Print Assumptions low.
