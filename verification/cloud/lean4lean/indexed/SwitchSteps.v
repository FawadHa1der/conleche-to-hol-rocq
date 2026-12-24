(** A counted presentation of the active relation. Every selected
    node entails delta, Direct iota, beta, then dual iota. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From LeanPort Require Import EagerPolicy WhnfPolicy.
From Joint Require Import ArrowMachine RunHeadMachine NestedPlan NestedLoop
  NestedActive NestedReflect MixedLoop MixedLookup MixedActive MixedReflect
  JointRest JointSafety JointRoute JointStop JointIdle.
From Joint Require Reopen.
From Joint Require Import MixedPublic JointLoop JointCore.
From Joint Require Import JointPublic BodyChecks IotaRun IotaRunTyped.
From Joint Require MixedExample.
From Joint Require Import Arrows WeakHead LabelledProgram SwitchKey.
From Joint Require Import SwitchTree.
From Joint Require Import SwitchImage.
From Joint Require PrefixMatchAlias.

Inductive steps (D:environment) : nat -> VExpr -> VExpr -> Prop :=
| stop e : steps D 0 e e
| next n e x y : move D e x -> steps D n x y -> steps D (S n) e y.

Lemma count_path E U G D e y :
  VWHRedS E U (JointPatterns.rules D) G e y <-> exists n, steps D n e y.
Proof.
  split.
  - intro h. apply VRTC_to_hd in h.
    induction h as [x|x z y h _ [n ih]].
    + exists 0. constructor.
    + exists (S n). exact (next (proj1 (JointPatterns.shape E U G D x z) h) ih).
  - intros [n h]. induction h as [|k x z y h _ ih].
    + exact VRTC_rfl.
    + exact (VRTC_head (proj2 (JointPatterns.shape E U G D x z) h) ih).
Qed.

Lemma compose D n x y k z : steps D n x y -> steps D k y z -> steps D (n+k) x z.
Proof.
  intros before after. induction before;[assumption|]. now econstructor; eauto.
Qed.

Theorem residual D n x y : steps D n x y ->
  forall k z, steps D k x z -> still D z ->
  exists l, k = n+l /\ steps D l y z.
Proof.
  induction 1 as [x|n x a y h _ ih];intros k z r nf.
  - exists k. auto.
  - inversion r as [|k' x' b z' s t];subst.
    + exfalso. exact (nf a h).
    + pose proof (JointNormal.unique h s) as eq. subst b.
      destruct (ih k' _ t nf) as [l [-> u]]. now exists l.
Qed.


Definition inst := [VLSucc VLZero].
Definition rhs := cons [] (VConst pname [VLParam 0]).

Lemma lookup : JointPatterns.body ds proofname rhs.
Proof.
  exists (PrefixMatchAlias.entry (PrefixMatchAlias.definition HintAbbrev)
    proofname [alpha] (target u) (make u)),(make u). repeat split;reflexivity.
Qed.

Lemma gate_path M i F b l r :
  steps ds 4
    (VApp (binary inst F l r i)
      (VApp (partial [VLZero] M (VLam (VSort VLZero) (atom b inst)) (VConst pname inst))
        (VConst proofname inst))) (side b l r).
Proof.
  pose proof (twin_demand inst F l r i twin) as ask.
  assert (closed : vclosed rhs) by (repeat split).
  refine (next (arg ask (arg (single_demand _ _ _ _ single)
    (JointPatterns.delta inst lookup closed))) _).
  refine (next (arg ask (JointPatterns.first [VLZero] M _ _ [] (VConst pname inst) single)) _).
  refine (next (arg ask (JointPatterns.beta ds _ _ _)) _).
  refine (next (JointPatterns.second inst F l r i b inst twin) _). constructor.
Qed.


Definition literal e := match read [] 0 e with Some X => X | None => VBVar 0 end.

Lemma gate_read ps d b l r L R :
  read ps d l = Some L -> read ps d r = Some R ->
  exists X, read ps d (gate b l r) = Some X /\ steps ds 4 X (side b L R).
Proof.
  intros left right.
  eexists. split;[|exact (gate_path (literal (SwitchKey.motive b))
    (literal (branch_index b)) (literal select) b L R)].
  cbn [gate TwinStep.call read]. rewrite left,right. destruct b;reflexivity.
Qed.

Theorem prefix ps d p q a : reads ps d p q -> well d a ->
  exists X, read ps d (code p a) = Some X /\
    steps ds (4*height a) X (labelled q (chosen a)).
Proof.
  intro rd. induction a as [t|b l ih r jh];intro ok.
  - eexists. split;[exact (emit_read rd ok)|constructor].
  - destruct (ih (proj1 ok)) as [L [rl pl]], (jh (proj2 ok)) as [R [rr pr]].
    destruct (gate_read b rl rr) as [X [rx step]]. exists X. split;[assumption|].
    cbn [height chosen]. rewrite Nat.mul_succ_r,Nat.add_comm.
    refine (compose step _). destruct b;assumption.
Qed.

Lemma to_ticks D n q t z : steps D n (labelled q t) z ->
  exists u, z = labelled q u /\ ticks n (forget t) (forget u) /\
    VRTClosure labelled_wh t u /\ forall p, ArrowMachine.count n (emit p t) (emit p u).
Proof.
  revert t z. induction n as [|n ih];intros t z h;inversion h;subst.
  - exists t. repeat split; [constructor|exact VRTC_rfl|intro; constructor].
  - match goal with
    | a : move D _ ?x, r : steps D n ?x _ |- _ =>
      pose proof (proj2 (JointPatterns.shape venv_empty 0 [] D _ _) a) as step;
      destruct (labelled_reflect (p:=q) step (t:=t) eq_refl) as [v [s <-]];
      destruct (ih v _ r) as (u & -> & y & z' & count')
    end.
    exists u. split; [reflexivity|]. split; [exact (ticks_more (forget_wh s) y)|].
    split; [exact (VRTC_head s z')|]. intro p. exact (more (raw_emit p s) (count' p)).
Qed.

Lemma from_ticks D n y z q : ticks n y z ->
  forall t, y = forget t ->
  exists u, z = forget u /\ steps D n (labelled q t) (labelled q u).
Proof.
  induction 1 as [y|n x v z h r ih];intros t eq.
  - exists t. split; [assumption|constructor].
  - destruct (forget_reflect h eq) as [j [a e]].
    destruct (ih _ (eq_sym e)) as [u [-> b]].
    exists u. split; [reflexivity|].
    exact (next (proj1 (JointPatterns.shape venv_empty 0 [] D _ _)
      (labelled_forward venv_empty 0 (JointPatterns.rules D) [] q a)) b).
Qed.


Theorem lengths ps d p q a X E U G k :
  reads ps d p q -> well d a -> read ps d (code p a) = Some X ->
  ((exists Y, steps ds k X Y /\ VWHNF E U (JointPatterns.rules ds) G Y) <->
    exists n u, k = 4*height a + n /\ ticks n (forget (chosen a)) u /\
      forall v, ~ wh_step u v).
Proof.
  intros rd ok x. destruct (prefix rd ok) as [Z [rz route]].
  rewrite x in rz. injection rz as <-. split.
  - intros [Y [h nf]].
    destruct (residual route h (proj1 (normal _ _ _ _ _) nf)) as [n [eq r]].
    destruct (to_ticks r) as (u & -> & t & _).
    exists n,(forget u). exact (conj eq (conj t
      (proj2 (labelled_whnf E U (JointPatterns.rules ds) G q u) nf))).
  - intros (n & u & -> & t & nf).
    destruct (from_ticks ds q t eq_refl) as [v [-> r]].
    exists (labelled q v). split; [exact (compose route r)|]. now apply labelled_whnf.
Qed.

Print Assumptions count_path.
Print Assumptions compose.
Print Assumptions residual.
Print Assumptions lookup.
Print Assumptions gate_path.
Print Assumptions gate_read.
Print Assumptions prefix.
Print Assumptions to_ticks.
Print Assumptions from_ticks.
Print Assumptions lengths.
