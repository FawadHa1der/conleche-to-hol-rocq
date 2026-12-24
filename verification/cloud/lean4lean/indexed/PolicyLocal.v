(** A closed local program in the body of a constant function
    erases the argument even when the body itself diverges. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

Lemma closed t d x : Arrows.scoped d t -> Syntax.subst d x (body t)=body t.
Proof.
  revert d. induction t as [i|a t ih|t left u right];intros d small.
  - change (Syntax.subst d x (EBVar i)=EBVar i). cbn [Arrows.scoped] in small.
    cbn [Syntax.subst]. rewrite (proj2 (Nat.eqb_neq i d) ltac:(lia)),
      (proj2 (Nat.ltb_ge d i) ltac:(lia)). reflexivity.
  - rewrite BottomView.lambda. cbn [Syntax.subst]. rewrite BottomView.subst. now rewrite ih.
  - change (EApp (Syntax.subst d x (body t)) (Syntax.subst d x (body u))=EApp (body t) (body u)).
    now rewrite (left _ (proj1 small)),(right _ (proj2 small)).
Qed.

Definition step mode env ps g f :=
  whnf_round_step (checker_mode mode f env ps) f env ps g.

Lemma finish mode env ps g f m e z :
  program g z ->
  whnf_core_step (checker_mode mode f env ps) f env ps false g e=
    PolicyCore.local mode f env ps g z ->
  run_whnf_rounds (S m) (step mode env ps g f) e=core f env ps g z.
Proof.
  intros pg eq. rewrite (PolicyCore.stable mode env ps env ps f pg) in eq.
  destruct (@core_sound env ps g f z pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.

Theorem beta mode env ps g f m a x :
  program g x ->
  run_whnf_rounds (S m) (step mode env ps g (S f))
    (EApp (body (ident a)) x) = core (S f) env ps g x.
Proof. intro pg. apply finish;[assumption|reflexivity]. Qed.

Lemma ignore_core mode env ps g f a t x : Arrows.scoped 0 t ->
  whnf_core_step (checker_mode mode (S f) env ps) (S f) env ps false g
    (EApp (body (Arrows.lam a t)) x) =
      PolicyCore.local mode (S f) env ps g (body t).
Proof.
  intro sc. rewrite BottomView.lambda.
  assert (e:core_beta (ELam NameAnon BDefault (paint a) (body t)) [x]=instantiate_many (body t) [x]) by (destruct t;reflexivity).
  change (PolicyCore.local mode (S f) env ps g (core_beta (ELam NameAnon BDefault (paint a) (body t)) [x])=PolicyCore.local mode (S f) env ps g (body t)).
  rewrite e.
  rewrite instantiate_many_single. unfold instantiate. now rewrite closed by assumption.
Qed.

Theorem ignore mode env ps g f m a t x : Arrows.scoped 0 t ->
  run_whnf_rounds (S m) (step mode env ps g (S f))
    (EApp (body (Arrows.lam a t)) x)=core (S f) env ps g (body t).
Proof.
  intro sc. apply finish;[exists 0,bottom,t;split;[intros i lt;lia|auto]|now apply ignore_core].
Qed.

Print Assumptions closed.
Print Assumptions finish.
Print Assumptions beta.
Print Assumptions ignore_core.
Print Assumptions ignore.
