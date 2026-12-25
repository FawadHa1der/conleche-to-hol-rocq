(** A pullback may introduce arbitrary local assumptions. It leaves
    every program, type and original variable slot in this fragment fixed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal LabelledProgram BottomWorld Pullback.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Section Fixed.
Context {f:nat -> VExpr -> VExpr} (cm:ConstantMap f).

Lemma tree_fixed a d : f d (A a)=A a.
Proof.
  induction a as [i|l il r ir] in d|-*.
  - change (f d (VForallE (VSort VLZero) (VBVar 0))=VForallE (VSort VLZero) (VBVar 0)).
    now rewrite (cm_pi cm),(cm_sort cm),(cm_bvar cm).
  - now rewrite fork,(cm_pi cm),il,ir.
Qed.

Lemma program t d : f d (labelled B t)=labelled B t.
Proof.
  induction t as [i|a t ih|l il r ir] in d|-*.
  - apply (cm_bvar cm).
  - change (f d (VLam (A a) (labelled B t))=VLam (A a) (labelled B t)).
    now rewrite (cm_lam cm),tree_fixed,ih.
  - cbn [labelled]. now rewrite (cm_app cm),il,ir.
Qed.

Lemma context G : cm_ctx f (telescope G)=telescope G.
Proof.
  induction G as [|a G ih];[reflexivity|].
  change (f (length (telescope G)) (A a)::cm_ctx f (telescope G)=A a::telescope G).
  now rewrite tree_fixed,ih.
Qed.
End Fixed.

Lemma tail E U H K : VCtxWF E U (H++K) -> VCtxWF E U K.
Proof. induction H;cbn;tauto. Qed.

Lemma closed t n : vclosedN n (labelled B t) -> Arrows.scoped n t.
Proof.
  induction t as [i|a t ih|l il r ir] in n|-*.
  - auto.
  - intros [_ ok]. exact (ih _ ok).
  - intros [p q]. exact (conj (il _ p) (ir _ q)).
Qed.

Lemma scope F U G t : VEnvWF F -> VExprWF F U (telescope G) (labelled B t) ->
  Arrows.scoped (length G) t.
Proof.
  intros wf [T h].
  pose proof (proj1 (VIsDefEq_closedN (VEnvWF_closed wf) h
    (VCtxWF_closed (VEnvWF_closed wf) (valid wf U G)))) as sc.
  unfold telescope in sc. rewrite length_map in sc. exact (@closed t _ sc).
Qed.

Lemma slots F U G : VEnvWF F -> proof_slots F U (telescope G) (length G).
Proof.
  intros wf i lt. apply nth_error_Some in lt.
  destruct (nth_error G i) as [a|] eqn:hit;[|contradiction].
  exists (A a). exact (conj (@VDF_bvar F U _ _ _ (@at_slot G i a hit)) (formed wf U _ a)).
Qed.

Print Assumptions tree_fixed.
Print Assumptions program.
Print Assumptions context.
Print Assumptions tail.
Print Assumptions closed.
Print Assumptions scope.
Print Assumptions slots.
