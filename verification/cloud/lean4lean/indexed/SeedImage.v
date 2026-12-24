From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

From Joint Require Import PrefixMatchStream PolicyPublic.
From Joint Require PrefixMatchDelta BottomAdmit BottomNormal BottomProgram
  DLeafMachine DLeafRealize SafeBeta.

From Joint Require Import LinkedDelta.

From Joint Require LinkedBeta LinkedFold LinkedTrace.

From Joint Require Import SeedGraph.

From Joint Require Import SeedCost.

From Joint Require Import SeedStep.

From Joint Require Import SeedRounds.

Definition valid_stop env k t :=
  match t with
  | evaluate _ u=>Arrows.scoped k u
  | sealed v=>linked env k v
  | unsupported=>True
  end.
Lemma valid_plan env k z : linked env k z ->
  forall p, valid_stop env k (stop (cost p z)).
Proof.
  induction z as [t|n s T z ih|r z ih] in k|-*;intros ok p;cbn [cost].
  - exact ok.
  - destruct (ReferenceWhnf.opens s);[|exact ok].
    specialize (ih 0 (proj2 ok) false). cbn [enter stop].
    destruct (stop (cost false z));cbn [valid_stop] in *;
      [exact (@LinkedDelta.widen _ 0 k (Nat.le_0_l k) ih)|
       exact (@SeedGraph.widen _ _ 0 k (Nat.le_0_l k) ih)|exact I].
  - specialize (ih k (proj2 ok) true).
    induction r as [a|e s j next] in ok,p|-*;cbn [scan];unfold apply_head;
      destruct (trap _ _);[exact I| |exact I|];
      destruct (ReferenceWhnf.opens _);try exact ok;cbn [enter stop].
    + unfold direct_next. pose proof (proj2 (proj1 ok)) as keep. unfold ready in keep.
      destruct (replacement a);[exact (@LinkedDelta.widen _ 0 k (Nat.le_0_l k) keep)|exact ih].
    + exact (next (conj (proj2 (proj1 ok)) (proj2 ok)) false).
Qed.

Definition output t y :=
  match t with
  | evaluate _ u=>image (body u) y
  | sealed v=>y=raw_term v
  | unsupported=>False
  end.
Lemma exit_image env ps g k e y d :
  slots g k -> valid_stop env k e -> d<=2 ->
  ((exists f,d<=f /\ yield env ps g f e=Accept y) <-> output e y).
Proof.
  intros sg ok bound. destruct e as [b t|v|];cbn [yield output].
  - assert (pg:program g (body t)) by (exists k,bottom,t;auto).
    split;[intros [f [_ yes]];eapply PolicyImage.sound;eassumption|].
    intros [path norm]. destruct (count_path path) as [n run].
    exists (n+2). split;[lia|]. apply (core_complete env ps pg run norm). destruct b;lia.
  - split;[intros [f [_ eq]];congruence|intros ->;exists d;auto].
  - split;[intros [f [_ eq]];discriminate|contradiction].
Qed.

Definition within mode z := steps (cost false z)<whnf_round_limit mode.
Definition returns mode env ps g z y :=
  exists f,whnf_method (checker_mode mode f env ps) g (raw_term z)=Accept y.
Theorem method mode env ps g k z f : slots g k -> linked env k z ->
  whnf_method (checker_mode mode (S f) env ps) g (raw_term z)=
    result_at env ps g (whnf_round_limit mode) f (cost false z).
Proof. intros sg ok. exact (@source_cost mode env ps g k z sg ok None (whnf_round_limit mode) f). Qed.

Theorem exact mode env ps g k z y : slots g k -> linked env k z ->
  (returns mode env ps g z y <-> within mode z /\ output (stop (cost false z)) y).
Proof.
  intros sg ok. rewrite <-(@exit_image env ps g k _ y _ sg (valid_plan ok false) (bound false z)).
  unfold within. split.
  - intros [[|f] eq];[discriminate|]. rewrite (@method mode env ps g k z f sg ok) in eq.
    unfold result_at in eq. destruct ((_<=?_) && (_<?_)) eqn:h;[|discriminate].
    rewrite andb_true_iff,Nat.leb_le,Nat.ltb_lt in h. split;[tauto|exists f;tauto].
  - intros [room [f [le yes]]]. exists (S f). rewrite (@method mode env ps g k z f sg ok).
    unfold result_at. rewrite (proj2 (Nat.leb_le _ _) le),(proj2 (Nat.ltb_lt _ _) room). exact yes.
Qed.
Theorem public env ps g k z f : slots g k -> linked env k z ->
  whnf (S f) env ps g (raw_term z)=
    result_at env ps g normal_whnf_rounds f (cost false z).
Proof.
  intros sg ok. unfold whnf. rewrite SeedGraph.supported.
  exact (@method NormalReduction env ps g k z f sg ok).
Qed.

Print Assumptions valid_plan.
Print Assumptions exit_image.
Print Assumptions method.
Print Assumptions exact.
Print Assumptions public.
