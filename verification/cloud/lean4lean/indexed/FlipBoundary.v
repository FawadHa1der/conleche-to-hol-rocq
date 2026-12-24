(** Below fuel three equality success forces literal coincidence
    of the emitted programs. This gives the exact threshold for
    transitivity at an unchanged fuel. *)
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
From Joint Require Import FlipRoute.
From Joint Require FlipChain.
Import AtomTight.
From Joint Require Import FlipSharp.
From Joint Require ArrowMachine.
From Joint Require FlipClosed.

Section Labels.
Variable bit : nat -> bool.

Lemma only_one t u a : price bit t u a<=1 -> body bit t=body bit u.
Proof.
  rewrite price_step. destruct (core_alpha_eq _ _) eqn:k;[intro;apply shortcut,k|].
  pose proof (fun t u a => AtomRaw.positive bit t u a) as pos.
  destruct t as [i|x t|g p],u as [j|y u|h q],a as [k'|a b];
    unfold fallback;try lia. specialize (pos t u b). lia.
Qed.

Lemma only_two G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  price bit t u a<=2 -> body bit t=body bit u.
Proof.
  intros lt ru. rewrite price_step. destruct (core_alpha_eq _ _) eqn:k;[intro;apply shortcut,k|].
  destruct t as [i|x t|g p],u as [j|y u|h q],a as [k'|a b];
    unfold fallback;try lia.
  intro room. destruct (@AtomCongruence.unpack bit G x t a b lt) as [dx _].
  destruct (@AtomCongruence.unpack bit H y u a b ru) as [dy _].
  now rewrite !AtomProof.lambda,dx,dy,(@only_one t u b ltac:(lia)).
Qed.

Lemma low G t u f : f<=2 ->
  AtomEquality.test bit G t u f=Accept tt -> body bit t=body bit u.
Proof.
  intros small ok. destruct (@FlipPublic.extract bit G t u f ok)
    as [m [n [a [b [l [r [eq [_ [_ [_ bound]]]]]]]]]].
  apply (@only_two G G t u a);[| |lia];apply AtomProof.of_synth;rewrite <-AtomCost.source.
  - now rewrite l.
  - now rewrite r,eq.
Qed.

Definition trans_at G f := forall t u v,
  AtomEquality.test bit G t u f=Accept tt ->
  AtomEquality.test bit G u v f=Accept tt ->
  AtomEquality.test bit G t v f=Accept tt.

Theorem small G f : f<=2 -> trans_at G f.
Proof.
  intros bound t u v l r. unfold AtomEquality.test in r |- *.
  now rewrite (@low G t u f bound l).
Qed.

Theorem boundary f : trans_at [] f <-> f<=2.
Proof.
  split;[|apply small]. intro trans. destruct (le_dec f 2) as [ok|big];[assumption|].
  destruct (@FlipClosed.sharp_closed bit f ltac:(lia)) as [t [u [v [[l [r [bad _]]] _]]]].
  specialize (trans t u v l r). congruence.
Qed.

Theorem uniform f : (forall G, trans_at G f) <-> f<=2.
Proof.
  split;[intro trans;apply boundary,trans|intros bound G;now apply small].
Qed.

End Labels.

Print Assumptions only_one.
Print Assumptions only_two.
Print Assumptions low.
Print Assumptions small.
Print Assumptions boundary.
Print Assumptions uniform.
