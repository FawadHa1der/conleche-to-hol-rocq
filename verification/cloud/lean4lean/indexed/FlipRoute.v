(** A transitive relaxation of the price test. At every common
    lambda prefix, allow paying for the generic proof-irrelevance
    path even when the checker must descend through two lambdas. *)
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
From Joint Require Import AtomPrice.
From Joint Require AtomRaw AtomTight AtomDecision.
From Joint Require Import FlipCost.
From Joint Require FlipPublic ShapeAlphaBase.
From Joint Require Import FlipCap.

Section Labels.
Variable bit : nat -> bool.

Fixpoint via a f (x y:expr) {struct a} : Prop :=
  S (fallback bit a) <= f \/
  (x=y /\ core_alpha_eq x y=true /\ 1<=f) \/
  match a,x,y with
  | arr p q, ELam _ _ _ t, ELam _ _ _ u =>
    1<=f /\ self bit p <= f-1 /\ via q (f-1) t u
  | _,_,_ => False
  end.

Lemma open_via a f x y :
  via a f x y <->
  S (fallback bit a) <= f \/
  (x=y /\ core_alpha_eq x y=true /\ 1<=f) \/
  match a,x,y with
  | arr p q, ELam _ _ _ t, ELam _ _ _ u =>
    1<=f /\ self bit p <= f-1 /\ via q (f-1) t u
  | _,_,_ => False
  end.
Proof. destruct a;reflexivity. Qed.

Lemma transitive a f x y z : via a f x y -> via a f y z -> via a f x z.
Proof.
  revert f x y z. induction a as [i|p ip q iq];intros f x y z l r.
  all: apply open_via in l;apply open_via in r;apply open_via.
  all: destruct l as [low|[[eq rest]|l]];[now left|subst;tauto|];
       destruct r as [low|[[eq rest]|r]];[now left|subst;tauto|];right;right.
  - contradiction.
  - destruct x,y,z;try contradiction.
    destruct l as [one [le left]],r as [_ [_ right]]. split;[assumption|].
    split;[assumption|]. eapply iq;eassumption.
Qed.

Lemma price_step t u a :
  price bit t u a =
  if core_alpha_eq (body bit t) (body bit u) then 1 else
  match t,u,a with
  | Arrows.lam _ v,Arrows.lam _ w,arr x y => S (Nat.max (self bit x) (price bit v w y))
  | _,_,_ => S (fallback bit a)
  end.
Proof. destruct t;reflexivity. Qed.

Lemma enter a f t u :
  price bit t u a<=f -> via a f (body bit t) (body bit u).
Proof.
  revert f t u. induction a as [i|p ip q iq];intros f t u;
    rewrite price_step,open_via;destruct (core_alpha_eq _ _) eqn:k;intro bound.
  all: try (right;left;split;[apply shortcut,k|tauto]).
  all: destruct t,u;try (now left).
  right;right. rewrite !AtomProof.lambda. split;[lia|]. split;[lia|]. apply iq;lia.
Qed.

Lemma leave a f t u :
  via a f (body bit t) (body bit u) -> price bit t u a<=f+2.
Proof.
  revert f t u. induction a as [i|p ip q iq];intros f t u;
    rewrite open_via;intros [low|[[_ [k one]]|next]].
  all: try (eapply Nat.le_trans;[apply bounded|];
            eapply Nat.le_trans;[apply (proj2 (floor_cap _ _))|lia]).
  all: try (rewrite price_step,k;lia).
  destruct t,u;try contradiction. rewrite !AtomProof.lambda in next.
  destruct next as [one [dom rest]]. apply iq in rest.
  rewrite price_step. destruct (core_alpha_eq _ _);lia.
Qed.

End Labels.

Print Assumptions transitive.
Print Assumptions enter.
Print Assumptions leave.
