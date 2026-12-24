(** A distinct selector and a distinct mismatch bit at each dynamic
    node. Number nodes in preorder, including both discarded subtrees
    and the chosen path. The public answer is independent of all bits. *)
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

Inductive layout :=
| returner (result:bool)
| fork (k j:nat) (b:bool) (l r:layout).

Fixpoint size a :=
  match a with
  | returner _ => 0
  | fork _ _ _ l r => S (size l + size r)
  end.
Fixpoint cost a :=
  match a with
  | returner _ => 1
  | fork _ j b l r => 2 + Nat.max (S j) (side b (cost l) (cost r))
  end.
Fixpoint result a :=
  match a with
  | returner b => b
  | fork _ _ b l r => side b (result l) (result r)
  end.

Fixpoint make (m:nat -> bool) s a :=
  match a with
  | returner b => terminal (program_at (side b SyncChoice.fn SyncChoice.alt))
  | fork k j b l r => decide (SyncSample.index k (xorb b (m s))) (SyncSample.guard j b)
      (make m (S s) l) (make m (S s + size l) r)
  end.
Definition program m s a := write DecisionChurch.p (make m s a).

Lemma ready m a : forall s, Gates.ready [] 0 (make m s a).
Proof.
  induction a as [b|k j b l ih r jh];intro s.
  - destruct b;[exact (SyncChoice.scope true)|exact (SyncChoice.scope false)].
  - cbn [make Gates.ready]. split;[eexists;apply index_read|].
    split;[apply guard_scope|]. split;auto.
Qed.

Lemma reading m s a : exists X, read [] 0 (program m s a) = Some X.
Proof. exact (Gates.readable DecisionChurch.readable (ready m a s)). Qed.

Lemma run m a : forall s, log [] empty_context DecisionChurch.p (make m s a)
  (cost a) (SyncChoice.output (result a)) (SyncChoice.output (result a)).
Proof.
  induction a as [b|k j b l ih r jh];intro s.
  - constructor. intros [|[|f]];destruct b;reflexivity.
  - cbn [make cost result]. eapply GatesTrace.selected.
    + apply SyncChoice.branch_clock.
    + apply SyncChoice.chooses.
    + destruct b;[apply ih|apply jh].
Qed.

Theorem public m s a f :
  whnf f ds [] empty_context (program m s a) = timed (cost a) f (SyncChoice.output (result a)).
Proof.
  exact (GatesTrace.exact_cost DecisionExamples.context DecisionChurch.readable
    (run m a s) (ready m a s) f).
Qed.

Theorem active m s a X E U G : read [] 0 (program m s a) = Some X ->
  VWHRedS E U (rules ds) G X (SyncChoice.view (result a)) /\
  VWHNF E U (rules ds) G (SyncChoice.view (result a)).
Proof.
  intro rx. apply (proj2 (@GatesActive.active_value [] empty_context 0 _ _
    DecisionExamples.context DecisionChurch.readable _ X _ E U G (ready m a s) rx)).
  do 3 eexists. exact (conj (run m a s) (SyncChoice.read_output (result a))).
Qed.

Definition agree (m w:nat -> bool) s n := forall i, s <= i < s+n -> m i = w i.

Lemma split_range m w s l r : agree m w s (S (l+r)) <->
  m s = w s /\ agree m w (S s) l /\ agree m w (S s + l) r.
Proof.
  unfold agree. split.
  - intro eq. split;[apply eq;lia|]. split;intros;apply eq;lia.
  - intros [here [left right]] i bounds.
    destruct (Nat.eq_dec i s) as [->|ne];[exact here|].
    destruct (Nat.lt_ge_cases i (S s+l));[apply left|apply right];lia.
Qed.

Lemma index_eq k b x y :
  SyncSample.index k (xorb b x) = SyncSample.index k (xorb b y) <-> x=y.
Proof.
  split;[|now intros ->]. induction k as [|k ih].
  - destruct b,x,y;try reflexivity;discriminate.
  - unfold SyncSample.index in *. cbn [pad]. injection 1. apply ih.
Qed.

Theorem distinct m w a : forall s,
  program m s a = program w s a <-> agree m w s (size a).
Proof.
  induction a as [b|k j b l ih r jh];intro s.
  - split;[unfold agree;cbn [size];intros;lia|reflexivity].
  - cbn [size]. rewrite split_range, <- (ih (S s)), <- (jh (S s+size l)), <- (index_eq k b).
    unfold program. cbn [make write]. unfold gate,TwinStep.call.
    split;[injection 1;auto|]. intros [-> [-> ->]]. reflexivity.
Qed.

Print Assumptions ready.
Print Assumptions reading.
Print Assumptions run.
Print Assumptions public.
Print Assumptions active.
Print Assumptions split_range.
Print Assumptions index_eq.
Print Assumptions distinct.
