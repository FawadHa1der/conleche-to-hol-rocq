(** Turning the syntactic threshold into an exact public criterion
    and realizing the earlier height bound at every height. *)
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

Section Labels.
Variable bit : nat -> bool.

Theorem criterion {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E) G t u f :
  AtomEquality.test bit G t u f=Accept tt <->
  fst (AtomDecision.forecast bit G t u)<=f /\
  VIsDefEqU E 0 (telescope bit G) (labelled (tag bit) t) (labelled (tag bit) u).
Proof.
  rewrite AtomDecision.accepted. apply and_iff_compat_l.
  apply (DLeafDecide.decision bit formed state).
Qed.

Lemma cap a :
  AtomCompare.bill bit a a <= S (depth (shape a)).
Proof.
  pose proof (@AtomProof.reflexive bit a (S (depth (shape a))) empty_context (le_n _)) as ok.
  rewrite AtomCompare.compare in ok.
  destruct (Nat.leb_spec (AtomCompare.bill bit a a) (S (depth (shape a))));
    [assumption|discriminate].
Qed.

Import AtomTight.

Theorem tight d :
  AtomDecision.forecast bit gamma (slot d 0) (slot d 1) = (d+3, Accept tt) /\
  AtomEquality.limit bit gamma (slot d 0) (slot d 1) = d+3.
Proof.
  unfold AtomDecision.forecast,AtomDecision.assess,AtomEquality.limit.
  rewrite first,second. cbn [fst snd].
  rewrite (proj2 (AtomCompare.agrees bit (tower d) (tower d)) eq_refl),exact_price,height.
  pose proof (cap (tower d)) as le. rewrite height in le.
  assert (w : work d <= 1) by (destruct d;cbn [work];lia).
  split;[f_equal|];lia.
Qed.

Corollary all_fuel d f :
  AtomEquality.test bit gamma (slot d 0) (slot d 1) f =
  if d+3 <=? f then Accept tt else Decline OutOfFuel.
Proof. rewrite AtomDecision.public,(proj1 (tight d)). reflexivity. Qed.

End Labels.

Print Assumptions criterion.
Print Assumptions cap.
Print Assumptions tight.
Print Assumptions all_fuel.
