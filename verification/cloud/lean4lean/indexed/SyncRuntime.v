(** A successful major is enough to predict public evaluation.
    The index need only be readable, even when it never normalizes. *)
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

Lemma run ps g p t u m b i l r k : clock p t u m -> answer u = Some b ->
  core (S (S k)) ds ps g (gate i (test p t) l r) =
    if m <=? k then core k ds ps g (side b l r) else Decline OutOfFuel.
Proof.
  intros [_ work] tag.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r i (test p t) [] k)|].
  specialize (work ps g k). unfold timed in work. destruct (m <=? k).
  - rewrite (exposed work). rewrite (DecisionActive.tag p tag).
    destruct b;[exact (@TwinCore.arm ds ps g one select l r i (test p t) [] k true)|
      exact (@TwinCore.arm ds ps g one select l r i (test p t) [] k false)].
  - unfold core_to_constructor. rewrite work. reflexivity.
Qed.

Section Input.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  {t u:tm Arrows.tree} {m:nat} {b:bool} {l r:decision}
  (local:slots g d) (rd:reads ps d p q) (vl:valid d l) (vr:valid d r)
  (clk:clock p t u m) (tag:answer u = Some b).

Let term i := gate i (test p t) (compile p l) (compile p r).
Let next := compile p (side b l r).
Let sel : valid d (side b l r) := match b as c return valid d (side c l r) with
  | true => vl | false => vr end.

Lemma price i f :
  core f ds ps g (term i) =
  if 2+m <=? f then core (f-2) ds ps g next else Decline OutOfFuel.
Proof.
  destruct f as [|[|k]];try reflexivity.
  unfold term. rewrite (run ps g i (compile p l) (compile p r) k clk tag).
  cbn [Nat.sub]. rewrite Nat.sub_0_r. unfold next. destruct b;reflexivity.
Qed.

Theorem public i X f : read ps d i = Some X ->
  whnf f ds ps g (term i) =
  if 2+m <=? f then whnf (f-2) ds ps g next else Decline OutOfFuel.
Proof.
  intros ri. unfold next. rewrite (DecisionTree.public local rd sel).
  fold next. rewrite <-(price i f). destruct f as [|k];[reflexivity|].
  destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
  destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
  pose proof (SyncTyping.reading (t:=test p t) ri rt rl rr) as rx.
  unfold whnf,term. rewrite (read_supported rx ds). apply DecisionCost.finish.
  fold (term i). rewrite price. destruct (_ <=? _);[|now left].
  destruct (DecisionTree.sound local rd sel (S k - 2)) as [bad|(y & hit & safe & _)].
  - now left.
  - right. exists y;auto.
Qed.
Theorem output i X y : read ps d i = Some X ->
  ((exists f, whnf f ds ps g (term i) = Accept y) <->
   (exists f, whnf f ds ps g next = Accept y)).
Proof.
  intro ri. split.
  - intros [f run]. rewrite (public f ri) in run.
    destruct (_ <=? _);[now exists (f-2)|discriminate].
  - intros [f run]. destruct (proj1 (@DecisionTrace.value ps g d p q _ f y local rd sel) run)
      as (n & z & t0 & le).
    exists (2+m+n). rewrite (public _ ri),(proj2 (Nat.leb_le (2+m) (2+m+n)) ltac:(lia)).
    apply (proj2 (@DecisionTrace.value ps g d p q _ _ y local rd sel)).
    exists n,z. split;auto;lia.
Qed.

Lemma route (E:VEnv) i : @sim ds ps d (term i) next.
Proof.
  assert (sub : @sim ds ps d (test p t) (TwinStep.ctor b one)).
  { intros X rx. assert (r0 : VRTClosure raw (test p t) (TwinStep.ctor b one)).
    { rewrite test_image. exists u. split;[exact (proj1 (proj1 clk))|symmetry;now apply DecisionActive.tag]. }
    destruct (@raw_reads ps d E 0 [] (rules ds) _ _ r0 X rx) as [Y [ry path]].
    exists Y. exact (conj ry (proj1 (paths _ _ _ _ _ _) path)). }
  unfold next. replace (compile p (side b l r)) with (side b (compile p l) (compile p r))
    by (destruct b;reflexivity).
  exact (@take_two ds ps d one select (compile p l) (compile p r) i (test p t) b one [] twin sub).
Qed.
End Input.

From Joint Require DecisionCanonical.

(** Exact same-result correspondence even when the operational
    choice is right. This only needs initial typing of the call. *)
Theorem active tr E U G ps g d p q t u m b l r i D X Y :
  chunks ds -> certified ds tr E -> VCtxWF E U G -> slots g d -> reads ps d p q ->
  valid d l -> valid d r -> clock p t u m -> answer u = Some b -> read ps d i = Some D ->
  let e := gate i (test p t) (compile p l) (compile p r) in
  read ps d e = Some X -> VExprWF E U G X ->
  ((exists f y, whnf f ds ps g e = Accept y /\ read ps d y = Some Y) <->
   VWHRedS E U (rules ds) G X Y /\ VWHNF E U (rules ds) G Y).
Proof.
  intros form state ctx local rd vl vr clk tag ri e rx wf.
  destruct (route vl vr clk tag E rx) as [Z [rz before]].
  assert (sel : valid d (side b l r)) by (destruct b;assumption).
  assert (ty : VHasType E U G Z goal).
  { destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    unfold e in rx. rewrite (SyncTyping.reading (t:=test p t) ri rt rl rr) in rx.
    injection rx as <-. destruct (proj1 (parts form state ctx _ _ _ _) wf) as (_ & _ & hl & hr).
    destruct b;cbn [side] in rz;[rewrite rl in rz|rewrite rr in rz];injection rz as <-;assumption. }
  pose proof (DecisionCanonical.exact form state Y ctx local rd sel rz ty) as next.
  split.
  - intros (f & y & run & ry).
    destruct (proj1 (output local rd vl vr clk tag y ri) (ex_intro _ f run)) as [j h].
    destruct (proj1 next (ex_intro _ j (ex_intro _ y (conj h ry)))) as [tail nf].
    exact (conj (VRTC_trans (proj2 (paths _ _ _ _ _ _) before) tail) nf).
  - intros [run nf].
    pose proof (proj2 (JointPublic.termination (proj1 (paths _ _ _ _ _ _) run)
      (proj1 (normal _ _ _ _ _) nf)) Z before) as after.
    destruct (proj2 next (conj (proj2 (paths _ _ _ _ _ _) after) nf)) as (j & y & h & ry).
    destruct (proj2 (output local rd vl vr clk tag y ri) (ex_intro _ j h)) as [f ok].
    now exists f,y.
Qed.

Print Assumptions run.
Print Assumptions price.
Print Assumptions public.
Print Assumptions output.
Print Assumptions route.
Print Assumptions active.
