(** End-to-end result for the checked fragment. A public check is
    enough. In particular there is no separate scope or termination
    premise for the seed, no delta oracle and no postulated equations. *)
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

From Joint Require Import LinkedBeta.

From Joint Require Import LinkedFold.

From Joint Require Import LinkedTrace.
From Joint Require SpineEqual.

From Joint Require Import LinkedCheck.

Definition accepts env G w t c f :=
  check f env [] (ctx G) (wrap w (body t)) (paint c)=Accept tt.

Definition stable env E G w t c y :=
  exists v u, Forall (known env) v /\ y=wrap v (body u) /\
  VIsDefEq E 0 (telescope G) (seen w t) (seen v u) (A c) /\
  forall n,
    (check n env [] (ctx G) y (paint c)=Accept tt <-> check_cost G v u c<=n) /\
    (check_defeq n env [] (ctx G) (wrap w (body t)) y=Accept tt <->
      compare_cost G w t v u<=n).

Definition safe_run env E w :=
  forall G t c f, accepts env G w t c f ->
    ((exists fuel y,whnf fuel env [] (ctx G) (wrap w (body t))=Accept y) <->
      within NormalReduction w) /\
    (forall fuel y,whnf fuel env [] (ctx G) (wrap w (body t))=Accept y ->
      stable env E G w t c y) /\
    forall mode,
      ((exists y,returns mode env [] (ctx G) w (body t) y) <-> within mode w) /\
      (forall y,returns mode env [] (ctx G) w (body t) y -> stable env E G w t c y).

Theorem checked env tr E a w :
  chunks env -> certified env tr E -> Forall (known env) (a::w) ->
  safe_run env E (a::w).
Proof.
  intros parts state valid G t c f yes.
  assert (methods:forall mode,
    ((exists y,returns mode env [] (ctx G) (a::w) (body t) y) <-> within mode (a::w)) /\
    (forall y,returns mode env [] (ctx G) (a::w) (body t) y -> stable env E G (a::w) t c y)).
  { intro mode.
    destruct (@LinkedCheck.reduce env tr E G parts state mode a w t c f valid yes) as [cost post].
    split;[exact cost|]. intros y hit. exact (@recheck env tr E G state _ _ _ _ valid (post y hit)). }
  destruct (methods NormalReduction) as [price post].
  pose proof (proj2 (@LinkedCheck.typed env tr E G state _ t c f valid yes)) as sc.
  assert (pg:program (ctx G) (body t)) by (exists (length G),bottom,t;auto using bindings).
  assert (equiv:forall y,
    (exists fuel,whnf fuel env [] (ctx G) (wrap (a::w) (body t))=Accept y) <->
    returns NormalReduction env [] (ctx G) (a::w) (body t) y).
  { intro y. rewrite (@normal env [] (ctx G) a w _ y pg (BottomRawInfer.support env t) valid).
    symmetry. exact (@PolicyImage.exact NormalReduction env [] (ctx G) a w _ y pg valid). }
  split.
  - rewrite <-price. split.
    + intros [fuel [y hit]]. exists y. apply equiv. now exists fuel.
    + intros [y hit]. apply equiv in hit as [fuel ok]. now exists fuel,y.
  - split;[|exact methods]. intros fuel y hit. apply post,equiv. now exists fuel.
Qed.

Lemma built env xs : chunks env -> chunks (SpineRun.install env xs).
Proof.
  revert env. induction xs as [|i xs ih];intros env valid;[exact valid|].
  apply ih. now apply constant_ok.
Qed.

Theorem admission env xs fuel out :
  chunks env -> realizable env -> SpineRun.linked env xs ->
  check_declarations fuel env (map SpineRun.request xs)=Accept out ->
  exists tr E,certified out tr E /\
    forall a w,Forall (available env xs) (a::w) -> safe_run out E (a::w).
Proof.
  intros parts real link done.
  destruct (proj1 (@SpineRun.replay env xs fuel out parts link) (conj real done))
    as [eq [[tr [E state]] _]].
  exists tr,E. split;[exact state|]. intros a w available_.
  exact (@checked out tr E a w (eq_ind_r chunks (built xs parts) eq) state
    (@links env xs fuel out _ link done available_)).
Qed.

Print Assumptions checked.
Print Assumptions built.
Print Assumptions admission.
