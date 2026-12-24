(** The dynamic compiler uses the fixed left index, even for a
    nonconstant guard. The exact typing obligation includes that index
    at every guard, including guards in discarded subtrees. *)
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

Definition required_type := VApp (B v) (P v).
Definition node T L R := spine v M L R (P v) T.

Lemma read_node ps d t l r T L R : read ps d t = Some T ->
  read ps d l = Some L -> read ps d r = Some R ->
  read ps d (DecisionTree.branch t l r) = Some (node T L R).
Proof. intros rt rl rr. exact (DecisionActive.shape rl rr rt). Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let info := TwinHead.recorded formed state (rec_present twin).
Let head := proj1 (proj2 info).

Lemma sufficient U G T L R : VHasType E U G T required_type ->
  VHasType E U G L goal -> VHasType E U G R goal ->
  VHasType E U G (node T L R) goal.
Proof.
  intros major left right.
  pose proof (@VHasType_const E U G nameF _ [v] head
    (Forall_cons v (I:vlevel_wf U v) (Forall_nil _)) eq_refl) as op.
  pose proof (VHasType_lam (@selector_type E U G v I) (@SwitchTyping.body tr E formed state U G)) as mot.
  pose proof (VHasType_app op mot) as f1.
  pose proof (VHasType_app f1 (VDF_defeqDF (VDF_symm (@at_minor tr E formed state U G true)) left)) as f2.
  pose proof (VHasType_app f2 (VDF_defeqDF (VDF_symm (@at_minor tr E formed state U G false)) right)) as f3.
  pose proof (VHasType_app f3 (index state U G true)) as f4.
  pose proof (VHasType_app f4 major) as f5. cbn in f5. rewrite vliftN_zero in f5.
  exact (VDF_defeqDF (fibre formed state (b:=true) major) f5).
Qed.
End History.

Fixpoint obligations E U G ps d p q a :=
  match a with
  | bundle m => all_typed E U G q m
  | ask t l r =>
      (exists X, read ps d (test p t) = Some X /\ VHasType E U G X required_type) /\
      obligations E U G ps d p q l /\ obligations E U G ps d p q r
  end.

Section Characterization.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let head := proj1 (proj2 (TwinHead.recorded formed state (rec_present twin))).
Context {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma necessary T L R : VExprWF E U G (node T L R) ->
  VHasType E U G T required_type /\ VHasType E U G L goal /\ VHasType E U G R goal.
Proof.
  intros [A ty]. destruct (TwinTyped.telescope wf inj head ctx ty)
    as (_ & _ & left & right & _ & major & _).
  split;[exact major|]. split.
  - exact (VDF_defeqDF (at_minor formed state true) left).
  - exact (VDF_defeqDF (at_minor formed state false) right).
Qed.

Context {ps:list name} {d:nat} {p:nat -> expr} {q:nat -> VExpr} (rd:reads ps d p q).

Theorem tree a : valid d a -> forall X, read ps d (compile p a) = Some X ->
  (VHasType E U G X goal <-> obligations E U G ps d p q a).
Proof.
  induction a as [m|t l ih r jh];intros ok X rx.
  - cbn [compile] in rx. rewrite (SwitchTyping.reading rd ok) in rx. injection rx as <-.
    exact (branches formed state ctx q m).
  - destruct ok as [_ [vl vr]].
    destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    change (read ps d (test p t) = Some T) in rt.
    cbn [compile] in rx. rewrite (read_node rt rl rr) in rx. injection rx as <-.
    cbn [obligations]. rewrite <- (ih vl L rl), <- (jh vr R rr).
    split.
    + intro ty. destruct (necessary (ex_intro _ goal ty)) as [major arms].
      split;[now exists T|exact arms].
    + intros [[Z [rz major]] [left right]]. rewrite rt in rz. injection rz as <-.
      exact (sufficient formed state major left right).
Qed.
Theorem exact t l r X : valid d (ask t l r) ->
  read ps d (compile p (ask t l r)) = Some X ->
  (VExprWF E U G X <-> obligations E U G ps d p q (ask t l r)).
Proof.
  intros ok rx. rewrite <- (tree ok rx). split;[|intro h;now exists goal].
  destruct ok as [_ [vl vr]].
  destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
  destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
  cbn [compile] in rx. rewrite (read_node (t:=test p t) rt rl rr) in rx. injection rx as <-.
  intro ty. destruct (necessary ty) as (major & left & right).
  exact (sufficient formed state major left right).
Qed.
End Characterization.

Print Assumptions read_node.
Print Assumptions sufficient.
Print Assumptions necessary.
Print Assumptions tree.
Print Assumptions exact.
