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

From Joint Require Import SeedImage.
From Joint Require ReferenceInfer ReferencePublic.

From Joint Require Import SeedDelta.

From Joint Require Import SeedFold.


Definition converges e :=
  match e with evaluate _ t=>wh_halts (forget t) | sealed _=>True | unsupported=>False end.

Theorem halts mode env ps g k z : slots g k -> linked env k z ->
  ((exists y,returns mode env ps g z y) <->
    within mode z /\ converges (stop (cost false z))).
Proof.
  intros sg hit.
  assert (out:(exists y,output (stop (cost false z)) y) <-> converges (stop (cost false z))).
  { destruct (stop (cost false z));cbn [converges output].
    - exact (PolicyTrace.reaches _ _).
    - split;[trivial|intro; eexists;reflexivity].
    - split;[intros [y bad];contradiction|contradiction]. }
  rewrite <-out. split.
  - intros [y ok]. apply (@SeedImage.exact mode env ps g k z y sg hit) in ok.
    split;[tauto|exists y;tauto].
  - intros [room [y ok]]. exists y. apply (@SeedImage.exact mode env ps g k z y sg hit). auto.
Qed.

Lemma normal env ps g z y :
  (exists f,whnf f env ps g (raw_term z)=Accept y) <->
    returns NormalReduction env ps g z y.
Proof.
  split;intros [[|f] yes];try discriminate;exists (S f);unfold whnf in *;
    rewrite SeedGraph.supported in *;assumption.
Qed.

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Theorem reduction mode z Y :
  linked env (length G) z -> VHasType E 0 g (view z) Y ->
  ((exists y,returns mode env [] (ctx G) z y) <->
    within mode z /\ stop (cost false z)<>unsupported).
Proof.
  intros hit ty. rewrite (@halts mode env [] (ctx G) _ z (@bindings G) hit).
  pose proof (@fold env tr E G parts state z hit false Y ty) as eq.
  destruct (stop (cost false z)) as [b t|v|];cbn [choice] in eq;cbn [converges].
  - pose proof (proj2 (@LinkedTrace.terminates env tr E G state t
      (ex_intro _ _ (VIsDefEq_refl_r eq)))) as halts. intuition discriminate.
  - intuition discriminate.
  - intuition congruence.
Qed.

Theorem preserve mode z Y y :
  linked env (length G) z -> VHasType E 0 g (view z) Y ->
  returns mode env [] (ctx G) z y ->
  exists v, linked env (length G) v /\ y=raw_term v /\ VIsDefEq E 0 g (view z) (view v) Y.
Proof.
  intros hit ty. rewrite (@SeedImage.exact mode env [] (ctx G) _ z y (@bindings G) hit).
  intros [_ out]. pose proof (@fold env tr E G parts state z hit false Y ty) as eq.
  pose proof (valid_plan hit false) as ok'.
  destruct (stop (cost false z)) as [b t|v|];cbn [choice] in eq;cbn [output] in out.
  - destruct (@LinkedTrace.local_image env tr E G state t _ Y y eq out) as [u [-> [red _]]].
    exists (seed u). split;[|now split].
    exact (proj1 (@LinkedTrace.terminates env tr E G state u (ex_intro _ _ (VIsDefEq_refl_r red)))).
  - exists v. auto.
  - contradiction.
Qed.
End History.

Print Assumptions halts.
Print Assumptions normal.
Print Assumptions reduction.
Print Assumptions preserve.
