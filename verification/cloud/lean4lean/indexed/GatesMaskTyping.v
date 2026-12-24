(** Exactly one program syntax in each layout is typable. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import NestedCore JointRoute DecisionTyping DecisionIndex.
From Joint Require Import SyncTyping.
From Joint Require Import JointPublic.
From Joint Require Reopen DecisionCanonical DecisionRigid.
From Joint Require Import Gates GatesTrace GatesActive GatesTyping GatesExact.
From Joint Require Import DecisionChurch SyncSample.
From Joint Require SyncChoice.
From Joint Require Import GatesMask.

Definition clean (_:nat) := false.

Section Certificate.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Lemma pair k j b x :
  GatesTyping.pair E 0 [] [] 0 (SyncSample.index k (xorb b x)) (major j b)
  <-> x = false.
Proof.
  rewrite (GatesTyping.compare formed state 0 (index_read k (xorb b x)) (major_read j b)
    (index_path k (xorb b x)) (major_path j b)).
  assert (idx : VExprWF E 0 [] (written k (xorb b x))) by (eexists;apply (index_typed state)).
  assert (maj : VExprWF E 0 [] (proof_term j b)) by (eexists;apply (major_typed formed state)).
  destruct b,x;cbn [xorb];intuition discriminate.
Qed.

Theorem aligned m a : forall s, GatesTyping.obligations E 0 [] [] 0
  DecisionChurch.p DecisionChurch.q (make m s a) <-> agree m clean s (size a).
Proof.
  induction a as [b|k j b l ih r jh];intro s.
  - split;[unfold agree;cbn [size];intros;lia|].
    intros _. destruct b;[exact (SyncChoice.output_type E true)|exact (SyncChoice.output_type E false)].
  - cbn [make GatesTyping.obligations size]. rewrite split_range,ih,jh.
    pose proof (pair k j b (m s)) as cmp. unfold major in cmp. rewrite cmp. reflexivity.
Qed.

Theorem well_typed m s a X : read [] 0 (program m s a) = Some X ->
  (VExprWF E 0 [] X <-> agree m clean s (size a)).
Proof.
  intro rx. destruct a as [b|k j b l r].
  - split;[unfold agree;cbn [size];intros;lia|].
    intros _. assert (eq : X = SyncChoice.view b).
    { assert (run : read [] 0 (program m s (returner b)) = Some (SyncChoice.view b))
        by (destruct b;reflexivity). congruence. }
    subst X. exists goal. apply SyncChoice.output_type.
  - rewrite <-aligned.
    exact (@GatesTyping.any tr E formed state 0 [] I [] 0 _ _ DecisionChurch.readable
      _ _ _ _ X (ready m (fork k j b l r) s) rx).
Qed.

Theorem unique m s a X : read [] 0 (program m s a) = Some X ->
  (VExprWF E 0 [] X <-> program m s a = program clean s a).
Proof. intro rx. rewrite distinct. exact (well_typed rx). Qed.

End Certificate.

Print Assumptions pair.
Print Assumptions aligned.
Print Assumptions well_typed.
Print Assumptions unique.
