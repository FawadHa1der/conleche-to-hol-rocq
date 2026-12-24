(** Unlike raw execution, typing detects the fixed left index. A
    closed guard that reduces to the other constructor cannot occupy
    this major slot at any number of level parameters. *)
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
From Joint Require Import DecisionExamples DecisionTyping.
From Joint Require DecisionChurch SwitchControl.

Section Typed.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.
Let base := proj1 (TwinHead.recorded formed state (rec_present twin)).

Lemma final_type U G ps d p t u X :
  VCtxWF E U G -> read ps d (test p t) = Some X ->
  VHasType E U G X required_type -> ends t u ->
  exists Y, read ps d (test p u) = Some Y /\ VHasType E U G Y required_type.
Proof.
  intros ctx rx ty [r nf].
  assert (r0 : VRTClosure raw (test p t) (test p u)) by (rewrite test_image;now exists u).
  destruct (@raw_reads ps d E U G (rules ds) _ _ r0 X rx) as [Y [ry path]].
  exists Y. exact (conj ry (VIsDefEq_refl_r (JointSafety.preserve formed state ctx path ty))).
Qed.

Lemma incompatible U :
  ~VHasType E U [] (TwinTyped.leaf false v) required_type.
Proof.
  intro ty. assert (ctx : VCtxWF E U []) by exact I.
  pose proof (@constructor_type E base U [] false v I) as right.
  pose proof (VIsDefEq_uniqU wf inj ctx ty right) as same.
  pose proof (VHasType_app (@family_type E (knowsB base) U v I []) (index state U [] true)) as form.
  pose proof (VIsDefEqU_of_l wf inj ctx same form) as eq.
  pose proof (proj2 (TwinHead.across formed state (rec_present twin) ctx eq)) as clash.
  pose proof (proj1 (@projections_untyped_exact E U v wf inj I) clash []) as bad.
  discriminate.
Qed.
Theorem must_choose_left U ps d p t u X b :
  read ps d (test p t) = Some X -> VHasType E U [] X required_type ->
  ends t u -> answer u = Some b -> b = true.
Proof.
  intros rx ty endpt choice. destruct b;[reflexivity|].
  destruct (final_type (G:=[]) (U:=U) I rx ty endpt) as [Y [ry h]].
  rewrite (DecisionActive.tag p choice) in ry.
  assert (Y = TwinTyped.leaf false v) by (injection ry;auto).
  subst Y. exfalso. exact (incompatible h).
Qed.

Theorem wrong_index U ps d p q t l r X u :
  reads ps d p q -> valid d (ask t l r) -> read ps d (compile p (ask t l r)) = Some X ->
  ends t u -> answer u = Some false -> ~VExprWF E U [] X.
Proof.
  intros rd ok rx endpt tag ty.
  destruct (proj1 (@DecisionTyping.exact tr E formed state U [] I ps d p q rd t l r X ok rx) ty)
    as [[T [rt ht]] _].
  discriminate (must_choose_left rt ht endpt tag).
Qed.
End Typed.

(** Every gate, including every discarded gate, must respect the index. *)
Fixpoint consistent (a:decision) : Prop :=
  match a with
  | bundle _ => True
  | ask t l r => (forall u, ends t u -> answer u <> Some false) /\
                   consistent l /\ consistent r
  end.

Theorem everywhere tr E U ps d p q a :
  chunks ds -> certified ds tr E -> obligations E U [] ps d p q a -> consistent a.
Proof.
  intros formed state. induction a as [m|t l ih r jh];[exact (fun _ => I)|].
  intros [[X [rx ty]] [left right]]. split;[|now split;auto].
  intros u endpt tag. discriminate (must_choose_left formed state rx ty endpt tag).
Qed.

Print Assumptions final_type.
Print Assumptions incompatible.
Print Assumptions must_choose_left.
Print Assumptions wrong_index.
Print Assumptions everywhere.
