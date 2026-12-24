(** The optimal uniform fuel has a strong triangle inequality.
    Its diagonal is a real checking cost and need not be zero.
    The difference from the direct cost reaches two on closed
    programs, even on the diagonal. *)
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
From Joint Require FlipBoundary.
From Joint Require FlipBridge.
From Joint Require FlipTariff.
From Joint Require FlipClosure.
From Joint Require FlipDiagonal.
From Joint Require FlipBind.
From Joint Require FlipDepth.

Section Labels.
Variable bit : nat -> bool.

Lemma touch G f t u : FlipClosure.pair bit G f t u <->
  exists k, FlipTariff.target bit G t u=Some k /\ k<=f.
Proof. rewrite <-FlipClosure.compress. apply FlipClosure.exact_budget. Qed.

Lemma lower G f t u :
  FlipClosure.pair bit G f t u -> FlipChain.linked bit G f t u.
Proof. rewrite touch. apply FlipTariff.exact. Qed.

Theorem domain G t u :
  (exists k, FlipTariff.target bit G t u=Some k) <->
  DLeafDecide.compare bit G t u=true.
Proof.
  split.
  - intros [k found].
    assert (yes : FlipClosure.pair bit G k t u).
    { apply touch. exists k. auto. }
    apply lower,FlipChain.finish,AtomDecision.accepted in yes. tauto.
  - intro eq.
    assert (ok : AtomEquality.test bit G t u (fst (AtomDecision.forecast bit G t u))=Accept tt).
    { apply AtomDecision.accepted. auto. }
    apply FlipChain.single,FlipClosure.realize,touch in ok.
    destruct ok as [k [found _]]. now exists k.
Qed.

Lemma reverse_pair G f t u : FlipClosure.pair bit G f t u -> FlipClosure.pair bit G f u t.
Proof.
  intros [w [left right]]. exists w. split;apply FlipPublic.symmetric;assumption.
Qed.

Theorem reverse G t u : FlipTariff.target bit G t u=FlipTariff.target bit G u t.
Proof.
  assert (both : forall f, (exists k, FlipTariff.target bit G t u=Some k /\ k<=f) <->
                           (exists k, FlipTariff.target bit G u t=Some k /\ k<=f)).
  { intro f. rewrite <-!touch. split;apply reverse_pair. }
  destruct (FlipTariff.target bit G t u) as [i|],(FlipTariff.target bit G u t) as [j|].
  - f_equal. apply Nat.le_antisymm.
    + destruct (proj2 (both j) (ex_intro _ j (conj eq_refl (le_n j)))) as [k [h le]].
      now injection h as ->.
    + destruct (proj1 (both i) (ex_intro _ i (conj eq_refl (le_n i)))) as [k [h le]].
      now injection h as ->.
  - destruct (proj1 (both i) (ex_intro _ i (conj eq_refl (le_n i)))) as [k [h _]]. discriminate.
  - destruct (proj2 (both j) (ex_intro _ j (conj eq_refl (le_n j)))) as [k [h _]]. discriminate.
  - reflexivity.
Qed.

Theorem triangle G t u v i j :
  FlipTariff.target bit G t u=Some i -> FlipTariff.target bit G u v=Some j ->
  exists k, FlipTariff.target bit G t v=Some k /\ k<=Nat.max i j.
Proof.
  intros first second. apply touch,FlipClosure.realize.
  eapply FlipChain.join with (u:=u);apply FlipTariff.exact.
  - exists i. split;[assumption|lia].
  - exists j. split;[assumption|lia].
Qed.

Lemma sharp G t u v f : gap bit G t u v f ->
  FlipTariff.target bit G t v=Some f /\ fst (AtomDecision.forecast bit G t v)=f+2.
Proof.
  intros [l [r [_ [miss done]]]].
  assert (at_f : FlipClosure.pair bit G f t v) by (exists u;auto).
  apply touch in at_f. destruct at_f as [k [found bound]].
  pose proof (proj2 (@FlipClosure.threshold bit G t v k found)) as interval.
  apply AtomDecision.timeout in miss. apply AtomDecision.accepted in done.
  rewrite found. split;[f_equal|];lia.
Qed.

Theorem depth n :
  FlipTariff.target bit [] (FlipDepth.start n) (FlipDepth.stop n)=Some (n+3) /\
  fst (AtomDecision.forecast bit [] (FlipDepth.start n) (FlipDepth.stop n))=n+3+2.
Proof. exact (sharp (proj1 (FlipDepth.exact bit n))). Qed.

Theorem diagonal f : 3<=f ->
  exists t, FlipTariff.target bit [] t t=Some f /\
    fst (AtomDecision.forecast bit [] t t)=f+2.
Proof.
  intro le. destruct (@FlipDiagonal.return_path bit f le) as [t [u h]].
  exists t. exact (sharp h).
Qed.

End Labels.

Print Assumptions domain.
Print Assumptions reverse.
Print Assumptions triangle.
Print Assumptions sharp.
Print Assumptions depth.
Print Assumptions diagonal.
