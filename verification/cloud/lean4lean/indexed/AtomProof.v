(** For a well-typed program the checker's proof-irrelevance shortcut
    can infer its type with argument checks disabled. *)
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

Section Labels.
Variable bit : nat -> bool.

Lemma paints a b : classify bit a=classify bit b -> paint bit a=paint bit b.
Proof.
  revert b. induction a as [i|a ia b ib];intros [j|x y];cbn [classify paint];try discriminate.
  - intro e. now injection e as ->.
  - intro e. injection e as l r. now rewrite (ia _ l),(ib _ r).
Qed.

Lemma stable t p : (forall i, p i=label_type bit i) -> emit p t = body bit t.
Proof.
  unfold body. revert p. induction t as [i|a b ih|f jf x jx];intros p eq;cbn [emit];[reflexivity| |].
  - rewrite (@AtomView.view bit a p eq),
      (@AtomView.view bit a (label_type bit) (fun i => eq_refl)).
    f_equal. transitivity (emit (label_type bit) b);[apply ih|symmetry;apply ih];
      intro i;unfold raise;try rewrite eq;unfold label_type;destruct (bit i);reflexivity.
  - now rewrite (jf _ eq),(jx _ eq).
Qed.

Lemma lambda a b :
  body bit (Arrows.lam a b)=ELam NameAnon BDefault (paint bit a) (body bit b).
Proof.
  unfold body at 1. cbn [emit]. rewrite (@AtomView.view bit a (label_type bit) (fun i => eq_refl)).
  f_equal. apply stable. intro i. unfold raise,label_type. destruct (bit i);reflexivity.
Qed.

Lemma of_synth G t a : DLeafDecide.synth bit G t=Some (classify bit a) ->
  typed (compatible bit) G t a.
Proof.
  intro ans. destruct (@DLeafDecide.witness bit G t _ ans) as [u [ok same]].
  eapply changeT;[exact ok|exact same].
Qed.

Definition unchecked n g := infer_step (checker (S n) ds []) (S n) ds [] false g.

Lemma unguarded n G t a : typed (compatible bit) G t a ->
  unchecked n (context_of bit G) (body bit t)=Accept (paint bit a).
Proof.
  induction 1 as [G i a slot|G a b t body_ok ih|G a t u b fn ih arg _|G t a b ok ih conv].
  - unfold unchecked,body. cbn [emit infer_step].
    rewrite AtomCost.lookup,slot. cbn [option_map binding_type]. now rewrite AtomView.lift.
  - rewrite lambda. unfold unchecked in *.
    cbn [context_of] in ih. cbn [infer_step]. now rewrite ih.
  - change (unchecked n (context_of bit G) (EApp (body bit t) (body bit u))=Accept (paint bit b)).
    unfold unchecked in *. cbn [infer_step]. rewrite ih. cbn [paint Syntax.bind].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold instantiate. now rewrite AtomView.subst.
  - rewrite ih. f_equal. apply paints,conv.
Qed.

Lemma infer_proof n G t a : typed (compatible bit) G t a ->
  infer_method (inference_only (checker (S (S n)) ds [])) (context_of bit G) (body bit t)
    =Accept (paint bit a).
Proof. apply unguarded. Qed.

Lemma universe n g a :
  sort_of (inference_only (checker (S (S n)) ds [])) g (paint bit a)
    = Accept (univ (shape a)).
Proof.
  unfold sort_of. set (rec := inference_only _).
  assert (eq : infer_method rec g (paint bit a)=Accept (ESort (univ (shape a))))
    by exact (@AtomView.sorted bit a n false g).
  rewrite eq. cbn [Syntax.bind].
  assert (w : whnf_method rec g (ESort (univ (shape a)))=Accept (ESort (univ (shape a))))
    by exact (@CrossBase.whnf_sort (S n) ds [] g _ (ShapeFrontSort.checked (shape a))).
  now rewrite w.
Qed.

Lemma reflexive a f g : S (depth (shape a))<=f ->
  MotiveUnder.conv g f (paint bit a) (paint bit a)=Accept true.
Proof.
  intro le. rewrite AtomCompare.compare.
  assert (same : forall b, AtomCompare.same bit b b=true)
    by (intro;now apply AtomCompare.agrees).
  rewrite same. enough (bound : AtomCompare.bill bit a a <= S (depth (shape a))).
  { now rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ bound le)). }
  clear le. induction a as [i|a ia b ib];cbn [AtomCompare.bill shape depth].
  - now rewrite Bool.eqb_reflx.
  - rewrite same. destruct (core_alpha_eq _ _);lia.
Qed.

End Labels.
Print Assumptions paints.
Print Assumptions stable.
Print Assumptions lambda.
Print Assumptions of_synth.
Print Assumptions unguarded.
Print Assumptions infer_proof.
Print Assumptions universe.
Print Assumptions reflexive.
