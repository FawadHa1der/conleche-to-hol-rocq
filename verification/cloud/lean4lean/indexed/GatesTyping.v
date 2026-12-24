(** Typing checks the whole tree, including the unselected child and
    every index. In a closed term context a pair of terminating programs
    can instead be checked separately with a comparison of their tags. *)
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
From Joint Require Import Gates.

Definition pair E U G ps d i t :=
  exists D T, read ps d i = Some D /\ read ps d t = Some T /\
    VHasType E U G D (LimitDecl.T v) /\ VHasType E U G T (VApp (B v) D).

Fixpoint obligations E U G ps d p q a :=
  match a with
  | terminal m => all_typed E U G q m
  | decide i t l r =>
      pair E U G ps d i (test p t) /\
      obligations E U G ps d p q l /\ obligations E U G ps d p q r
  end.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Lemma compare U ps d i t D T b c :
  read ps d i = Some D -> read ps d t = Some T ->
  VRTClosure raw i (branch_index c) -> VRTClosure raw t (TwinStep.ctor b one) ->
  (pair E U [] ps d i t <-> VExprWF E U [] D /\ VExprWF E U [] T /\ b = c).
Proof.
  intros ri rt pi pt.
  destruct (@raw_reads ps d E U [] (rules ds) _ _ pi D ri) as [Y [ry sy]].
  destruct (@raw_reads ps d E U [] (rules ds) _ _ pt T rt) as [Z [rz sz]].
  assert (Y = TwinTyped.tag c v) by (destruct c;injection ry;auto).
  assert (Z = TwinTyped.leaf b v) by (destruct b;injection rz;auto).
  subst Y Z.
  pose proof (SwitchControl.identity E U []) as ty.
  pose proof (agreement (U:=U) formed state SwitchControl.fn SwitchControl.fn (proj1 (paths _ _ _ _ _ _) sy)
    (proj1 (paths _ _ _ _ _ _) sz)) as eq.
  rewrite (@parts tr E formed state U [] I) in eq.
  unfold pair. rewrite ri,rt. split.
  - intros (D' & T' & e & f & hd & ht). injection e as <-. injection f as <-.
    destruct (proj1 eq (conj hd (conj ht (conj ty ty)))) as (a & b' & same & _).
    now split;[|split].
  - intros (a & b' & same).
    destruct (proj2 eq (conj a (conj b' (conj same (conj ty ty))))) as (hd & ht & _).
    exists D,T. auto.
Qed.

Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G)
  {ps:list name} {d:nat} {p:nat -> expr} {q:nat -> VExpr} (rd:reads ps d p q).

Lemma canonical i t l r : VExprWF E U G (node i t l r) <->
  VHasType E U G (node i t l r) goal.
Proof.
  split;[|intro h;now exists goal].
  rewrite (parts formed state ctx). intros (idx & maj & left & right).
  exact (intro_node formed state ctx idx maj left right).
Qed.

Theorem tree a : ready ps d a -> forall X, read ps d (write p a) = Some X ->
  (VHasType E U G X goal <-> obligations E U G ps d p q a).
Proof.
  induction a as [m|i t l ih r jh];intros ok X rx.
  - cbn [write] in rx. rewrite (SwitchTyping.reading rd ok) in rx. injection rx as <-.
    exact (branches formed state ctx q m).
  - destruct ok as [[D ri] [_ [vl vr]]].
    destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    change (read ps d (test p t) = Some T) in rt.
    cbn [write] in rx. rewrite (SyncTyping.reading ri rt rl rr) in rx. injection rx as <-.
    cbn [obligations]. rewrite <- (ih vl L rl), <- (jh vr R rr), <-canonical,
      (parts formed state ctx).
    unfold pair. rewrite ri,rt. split.
    + intros (idx & maj & left & right). split;[now exists D,T|now split].
    + intros [(D' & T' & e & f & idx & maj) arms]. injection e as <-. injection f as <-. auto.
Qed.

Theorem any i t l r X : ready ps d (decide i t l r) ->
  read ps d (write p (decide i t l r)) = Some X ->
  (VExprWF E U G X <-> obligations E U G ps d p q (decide i t l r)).
Proof.
  intros ok rx. rewrite <- (tree ok rx).
  destruct ok as [[D ri] [_ [vl vr]]].
  destruct (Gates.readable rd vl) as [L rl],(Gates.readable rd vr) as [R rr].
  destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
  cbn [write] in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
  injection rx as <-. apply canonical.
Qed.
End History.

Print Assumptions compare.
Print Assumptions canonical.
Print Assumptions tree.
Print Assumptions any.
