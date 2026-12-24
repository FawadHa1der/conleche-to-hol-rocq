(** Check arbitrary alternation in the other order as well.
    These typed terms return an open proposition. *)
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
From Joint Require Import SwitchSteps MixedExample.

Definition field := VBVar 0.
Definition packed := cons [] field.
Definition tag := atom true inst.
Definition view e := match read [] 1 e with Some X => X | None => field end.
Definition dual := binary inst (view mot) packed packed (view index).
Definition unbox u M b := partial [u] (view M) (VLam (VSort VLZero) b) field.
Definition round u M b X := VApp (unbox u M b) (VApp dual X).

Lemma under f k X Y : demand ds f -> steps ds k X Y ->
  steps ds k (VApp f X) (VApp f Y).
Proof.
  intro ask. induction 1 as [|k x a y step run ih];[constructor|].
  exact (SwitchSteps.next (JointPatterns.arg ask step) ih).
Qed.

Lemma triple k X u M b : steps ds k X tag ->
  steps ds (k+3) (round u M b X) (vinst0 b field).
Proof.
  intro h. unfold round.
  refine (SwitchSteps.compose (under (single_demand _ _ _ _ single)
    (under (twin_demand _ _ _ _ _ twin) h)) _).
  refine (SwitchSteps.next (JointPatterns.arg (single_demand _ _ _ _ single)
    (JointPatterns.second inst (view mot) packed packed (view index) true inst twin)) _).
  refine (SwitchSteps.next (JointPatterns.first _ _ _ _ [] field single) _).
  refine (SwitchSteps.next (JointPatterns.beta ds _ _ _) _). constructor.
Qed.

Lemma middle n :
  exists X, read [] 1 (MixedExample.chain n) = Some X /\ steps ds (3*n) X tag.
Proof.
  induction n as [|n [X [r path]]];[exists tag;split;[reflexivity|constructor]|].
  exists (round VLZero back tag X). split.
  - cbn [MixedExample.chain pop push TwinStep.call redex ExecutableIota.call ExecutableIota.start
      Singleton.argument Singleton.indexed read]. rewrite r. reflexivity.
  - rewrite Nat.mul_succ_r. exact (triple VLZero back tag path).
Qed.

Lemma full n :
  exists X, read [] 1 (term n) = Some X /\ steps ds (3*n+3) X field.
Proof.
  destruct (middle n) as [X [r path]].
  exists (round (VLSucc VLZero) outer field X). split.
  - cbn [term answer push TwinStep.call redex ExecutableIota.call ExecutableIota.start
      Singleton.argument Singleton.indexed read]. rewrite r. reflexivity.
  - exact (triple (VLSucc VLZero) outer field path).
Qed.

Theorem all n :
  exists E X, rebuild ds = Some E /\ read [] 1 (term n) = Some X /\
    (forall f, whnf f ds [] g (term n) = timed (5+2*n) f x) /\
    steps ds (3*n+3) X field /\ outcome ds E 0 X field field /\
    VIsDefEq E 0 G X field (VSort VLZero).
Proof.
  destruct checked as (_ & _ & _ & tr & E & _ & state & form & rb & _).
  destruct (full n) as [X [r path]].
  destruct (source n form state) as [Y [ry ty]]. rewrite r in ry. injection ry as <-.
  destruct all_depths as [_ [A [_ [_ calc]]]].
  assert (nf : still ds field) by (intros z h; inversion h).
  pose proof (proj2 (SwitchSteps.count_path E 0 G ds X field) (ex_intro _ _ path)) as steps'.
  exists E,X. split;[exact rb|]. split;[exact r|]. split;[exact (proj1 (calc n))|].
  split;[exact path|]. split;[|exact (preserve form state (ctx E) steps' ty)].
  pose proof (proj1 (paths _ _ _ _ _ _) steps') as pth.
  destruct (report form state 0 pth (JointRest.fresh nf)) as [Z [rep out]].
  pose proof (proj1 (paths _ _ _ _ _ _) (proj1 (proj2 (out G)))) as rest.
  assert (field = Z) by (apply VRTC_to_hd in rest;inversion rest;subst;
    [reflexivity|exfalso;eapply nf;eassumption]).
  subst Z. exact (conj rep out).
Qed.

(** Raw reduction is independent of the selector and the spelling
    and even the value of the constructor universe. *)
Lemma raw w (b:bool) W : vlevel_of_level [] w = Some W ->
  exists X, read [] 1 (via w (side b 1 0)) = Some X /\ steps ds 3 X field.
Proof.
  intro r. exists (VApp (unbox (VLSucc VLZero) outer field)
    (VApp (binary inst (view mot) packed packed (view (selector one (side b 1 0)))) (atom true [W]))).
  split.
  - cbn [via answer TwinStep.call redex ExecutableIota.call ExecutableIota.start
      Singleton.argument Singleton.indexed read arguments]. rewrite r. destruct b;reflexivity.
  - refine (SwitchSteps.next (JointPatterns.arg (single_demand _ _ _ _ single)
      (JointPatterns.second inst _ packed packed _ true [W] twin)) _).
    refine (SwitchSteps.next (JointPatterns.first _ _ _ _ [] field single) _).
    refine (SwitchSteps.next (JointPatterns.beta ds _ _ _) _). constructor.
Qed.

Print Assumptions under.
Print Assumptions triple.
Print Assumptions middle.
Print Assumptions full.
Print Assumptions all.
Print Assumptions raw.
