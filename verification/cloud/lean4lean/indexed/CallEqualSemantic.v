(** A successful source sample names a canonical proposition.
    Conversely any declaratively well-formed operand has such a
    sample. Proof irrelevance and uniqueness of typing then decide
    equality, including pairs headed by different global constants. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic.
From Joint Require CallEqualRaw CallEqualCost.

Definition describes E G x (s:sample) :=
  (VExprWF E 0 (telescope G) x -> exists a, snd s=returns a) /\
  (forall a, snd s=returns a -> VHasType E 0 (telescope G) x (A a)).

Section World.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variable G:list Arrows.tree.

Lemma local t : describes E G (labelled B t) (analyze G t).
Proof.
  split.
  - intro good. apply (@BottomProgram.inhabits E wf inj 0 G t) in good.
    rewrite <-BottomCost.source in good. unfold meaning in good.
    destruct (snd (analyze G t));[now eexists|contradiction].
  - intros a e. apply (@BottomProgram.accepted E wf inj 0 G t a).
    rewrite <-BottomCost.source. unfold meaning. now rewrite e.
Qed.

Lemma named n a b t :
  VHasType E 0 (telescope G) (VConst n []) (A (arr a b)) ->
  describes E G (invoke n t) (sample_at a b G t).
Proof.
  intro op. split.
  - intro good. apply (@ReferenceType.inhabits E wf inj 0 G n a b op t) in good.
    apply (@ReferencePublic.accepted a b G t) in good.
    destruct (snd (sample_at a b G t));[now eexists|].
    destruct good as [X bad]. discriminate.
  - intros c eq. rewrite <-(@CallEqualCost.call_type a b G t c eq).
    apply (@ReferenceType.apply_arg E wf inj 0 G n a b op t).
    apply (@ReferencePublic.accepted a b G t). rewrite eq. now eexists.
Qed.

Theorem equivalent t u x y : describes E G t x -> describes E G u y ->
  (CallEqualCost.match_types x y <-> VIsDefEqU E 0 (telescope G) t u).
Proof.
  intros [pickL left] [pickR right]. split.
  - intros (a & b & l & r & same).
    apply BottomCompare.agrees in same.
    assert (eq : A a=A b) by (apply BottomWorld.same;exact same).
    exists (A a). apply (VDF_proofIrrel (formed wf 0 _ a));[now apply left|].
    rewrite eq. now apply right.
  - intros [Y eq].
    destruct (pickL (ex_intro _ _ (VIsDefEq_refl_l eq))) as [a l].
    destruct (pickR (ex_intro _ _ (VIsDefEq_refl_r eq))) as [b r].
    exists a,b. split;[exact l|]. split;[exact r|].
    apply BottomCompare.agrees.
    pose proof (VIsDefEqU_of_l wf inj (valid wf 0 G) (ex_intro _ _ eq) (left a l)) as aligned.
    exact (proj1 (@rigid E wf inj 0 _ a b (valid wf 0 G))
      (VIsDefEq_uniqU wf inj (valid wf 0 G) (VIsDefEq_refl_r aligned) (right b r))).
Qed.

End World.

Print Assumptions local.
Print Assumptions named.
Print Assumptions equivalent.
