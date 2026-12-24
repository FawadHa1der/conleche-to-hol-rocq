(** Public normalization, active normalization from the whole tree
    and untyped weak-head halting of the chosen leaf all agree. *)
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

Lemma keys ps g d b : slots g d -> @sim ds ps d (key b) (TwinStep.ctor b one).
Proof.
  intros local X r. destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & form & _).
  assert (ok : whnf 4 ds ps g (key b) = Accept (TwinStep.ctor b one)).
  { unfold whnf. rewrite (read_supported r ds). exact (open_key ps g b 3). }
  destruct (@JointPublic.public ds tr E form state (with_direct state eq_refl)
    ps g d (key b) X 4 _ local r ok) as (_ & Y & Z & _ & _ & ry & _ & run).
  exists Y. split;[exact ry|]. apply (paths E (length ps) []). exact (proj1 (run [])).
Qed.

Lemma route ps g d p a : slots g d -> @sim ds ps d (code p a) (emit p (chosen a)).
Proof.
  intro local. induction a as [t|b l ih r jh];[apply JointRoute.identity|].
  refine (link (@take_two ds ps d one select (code p l) (code p r)
    (branch_index b) (key b) b one [] twin (@keys ps g d b local)) _).
  destruct b;assumption.
Qed.

Section Tree.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  {a:menu} (loc:slots g d) (rd:reads ps d p q) (sc:well d a).

Theorem active E U G X Y :
  read ps d (code p a) = Some X ->
  ((exists f z, whnf f ds ps g (code p a) = Accept z /\ read ps d z = Some Y) <->
    VWHRedS E U (JointPatterns.rules ds) G X Y /\ VWHNF E U (JointPatterns.rules ds) G Y).
Proof.
  intro rx. destruct (@route ps g d p a loc X rx) as [L [rl prefix]].
  rewrite (emit_read rd (scope sc)) in rl. injection rl as <-.
  pose proof (project_result ds E U (JointPatterns.rules ds) G Y loc (scope sc) rd) as base.
  split.
  - intros [f [z [ok r]]].
    destruct (proj1 (@SwitchTree.output ps g d p q a loc rd sc z) (ex_intro _ _ ok)) as [k h].
    destruct (proj1 base (ex_intro _ k (ex_intro _ z (conj h r)))) as [path nf].
    split;[|exact nf]. exact (VRTC_trans (proj2 (paths E U G _ _ _) prefix) path).
  - intros [path nf].
    pose proof (proj1 (paths _ _ _ _ _ _) path) as all.
    pose proof (proj1 (normal _ _ _ _ _) nf) as stop.
    pose proof (proj2 (termination all stop) _ prefix) as endpt.
    destruct (proj2 base (conj (proj2 (paths E U G _ _ _) endpt) nf)) as [f [z [ok r]]].
    destruct (proj2 (@SwitchTree.output ps g d p q a loc rd sc z) (ex_intro _ _ ok)) as [k h]. exists k,z;auto.
Qed.

Theorem halts :
  (exists f y, whnf f ds ps g (code p a) = Accept y) <-> wh_halts (forget (chosen a)).
Proof.
  rewrite <- (ArrowMachine.halting ds loc (scope sc) rd). split;intros [f [y run]].
  - destruct (proj1 (@SwitchTree.output ps g d p q a loc rd sc y) (ex_intro _ f run)) as [k h]. now exists k,y.
  - destruct (proj2 (@SwitchTree.output ps g d p q a loc rd sc y) (ex_intro _ f run)) as [k h]. now exists k,y.
Qed.

Theorem divergent : ~wh_halts (forget (chosen a)) <->
  forall f, whnf f ds ps g (code p a) = Decline OutOfFuel.
Proof.
  split.
  - intros h f. rewrite (@SwitchTree.public ps g d p q a loc rd sc f).
    destruct (guard _ _);[apply (proj1 (runs_out ds loc (scope sc) rd) h)|reflexivity].
  - intros h run. destruct (proj2 halts run) as [f [y ok]]. now rewrite h in ok.
Qed.
End Tree.

Print Assumptions keys.
Print Assumptions route.
Print Assumptions active.
Print Assumptions halts.
Print Assumptions divergent.
