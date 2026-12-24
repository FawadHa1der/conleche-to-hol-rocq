(** A successful public WHNF call yields a prefix of a unique
    terminating active reduction. No totality or typing premise is
    needed for the reduction. Typing adds preservation along the path. *)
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

Lemma termination ds X Z : path ds X Z -> still ds Z ->
  Acc (fun y x => move ds x y) X /\
  forall Y, path ds X Y -> path ds Y Z.
Proof.
  intros run. apply VRTC_to_hd in run.
  induction run as [x|x y z h rest ih];intro nf.
  - split.
    + constructor. intros y step. exfalso. exact (nf y step).
    + intros Y p. apply VRTC_to_hd in p. inversion p;subst;[exact VRTC_rfl|].
      exfalso. eapply nf;eassumption.
  - destruct (ih nf) as [acc tail]. split.
    + constructor. intros a step. now rewrite <-(unique h step).
    + intros Y p. apply VRTC_to_hd in p. inversion p as [|q v r step after];subst.
      * exact (VRTC_head h (VRTC_of_hd rest)).
      * apply tail. rewrite (unique h step). exact (VRTC_of_hd after).
Qed.

Lemma unique_end ds X Y Z : path ds X Z -> still ds Z ->
  path ds X Y -> still ds Y -> Y = Z.
Proof.
  intros p nz q ny. pose proof (proj2 (termination p nz) _ q) as tail.
  apply VRTC_to_hd in tail. inversion tail;subst;[reflexivity|exfalso;eapply ny;eassumption].
Qed.

Definition outcome ds E U X Y Z :=
  (Y = Z \/ repair ds Y Z) /\
  (forall G, VWHRedS E U (rules ds) G X Y /\ VWHRedS E U (rules ds) G Y Z /\
    VWHNF E U (rules ds) G Z /\
    Acc (fun y x => VWHRed E U (rules ds) G x y) X /\
    forall W, VWHRedS E U (rules ds) G X W ->
      VWHRedS E U (rules ds) G W Z /\
      (VWHNF E U (rules ds) G W <-> W = Z) /\
      forall T, VCtxWF E U G -> VHasType E U G X T ->
        VIsDefEq E U G X W T /\ VIsDefEq E U G W Z T).

Definition concludes ds E := forall ps g d e X f y,
  slots g d -> read ps d e = Some X -> whnf f ds ps g e = Accept y ->
  exists m Y Z, 0 < m <= f /\
    (forall j, whnf j ds ps g e = timed m j y) /\
    read ps d y = Some Y /\ outcome ds E (length ps) X Y Z.

Section History.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E).

Theorem report U X Y : path ds X Y -> completed ds Y ->
  exists Z, outcome ds E U X Y Z.
Proof.
  intros prefix [Z [nf fixup]]. exists Z. split;[exact fixup|]. intro G.
  pose proof (finish fixup) as suffix.
  pose proof (VRTC_trans prefix suffix) as all.
  destruct (termination all nf) as [acc final].
  split;[apply paths;exact prefix|]. split;[apply paths;exact suffix|].
  split;[apply normal;exact nf|]. split.
  - clear -acc. induction acc as [x _ ih]. constructor. intros y h.
    apply ih. exact (proj1 (JointPatterns.shape _ _ _ _ _ _) h).
  - intros W seg. pose proof (proj1 (paths _ _ _ _ _ _) seg) as short.
    pose proof (final W short) as left. apply (proj2 (paths E U G _ _ _)) in left.
    split;[exact left|]. split.
    + rewrite normal. split;[exact (unique_end all nf short)|now intros ->].
    + intros T ctx ty. pose proof (preserve formed state ctx seg ty) as p.
      exact (conj p (preserve formed state ctx left (VIsDefEq_refl_r p))).
Qed.

Context (subset:allowed ds).

Theorem public : concludes ds E.
Proof.
  intros ps g d e X f y slots rd run.
  destruct (@MixedPublic.public ds tr E formed state subset ps g d e X f y slots rd run)
    as (m & Y & cap & exact & ry & _).
  destruct f as [|k];[discriminate|].
  unfold whnf in run. rewrite (read_supported rd ds) in run.
  destruct (@JointLoop.loop ds ps g tr E d formed state k
    (@JointCore.cores ds ps g tr E d formed state subset slots k) limit e X y rd run)
    as [prefix ready].
  destruct (prefix X rd) as [Y' [r p]]. rewrite ry in r. injection r as <-.
  destruct (report (length ps) p (ready Y ry)) as [Z full].
  exists m,Y,Z. exact (conj cap (conj exact (conj ry full))).
Qed.
End History.

Print Assumptions termination.
Print Assumptions unique_end.
Print Assumptions report.
Print Assumptions public.
