(** Give each returned result exact public type-checking and conversion
    thresholds. These two checks are done on the actual expressions,
    with no erasure at the interface. *)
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

Definition check_cost G w t c :=
  BottomCheck.price (SpineInfer.cost (map sig w) G t) c.
Definition compare_cost G w t v u :=
  fst (SpineEqual.forecast G (map sig w) t (map sig v) u).

Section Linked.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let g:=telescope G.

Theorem recheck w t c y :
  Forall (known env) w -> residual env E g w t (A c) y ->
  exists v u, Forall (known env) v /\ y=wrap v (body u) /\
    VIsDefEq E 0 g (seen w t) (seen v u) (A c) /\
    forall n,
      (check n env [] (ctx G) y (paint c)=Accept tt <-> check_cost G v u c<=n) /\
      (check_defeq n env [] (ctx G) (wrap w (body t)) y=Accept tt <->
          compare_cost G w t v u<=n).
Proof.
  intros found_w (v & u & found_v & -> & eq). exists v,u.
  split;[exact found_v|]. split;[reflexivity|]. split;[exact eq|].
  intro n. rewrite <- !same. split.
  - rewrite (@SpineType.checking env tr E state _ G u c n (signatures found_v)).
    split;[intros [ok _];exact ok|intro ok;exact (conj ok (VIsDefEq_refl_r eq))].
  - rewrite (@SpineEqual.equality env tr E state G _ t _ u n (signatures found_w) (signatures found_v)).
    split;[intros [ok _];exact ok|intro ok;split;[exact ok|now exists (A c)]].
Qed.

Theorem typed w t c f :
  Forall (known env) w -> check f env [] (ctx G) (wrap w (body t)) (paint c)=Accept tt ->
  VHasType E 0 g (seen w t) (A c) /\ Arrows.scoped (length G) t.
Proof.
  intros found. rewrite <-same,(@SpineType.checking env tr E state _ G t c f (signatures found)).
  intros [_ ty]. split;[exact ty|].
  exact (proj1 (@terminates env tr E G state t (@seed env tr E G state w t (A c) found ty))).
Qed.

Theorem reduce mode a w t c f :
  Forall (known env) (a::w) ->
  check f env [] (ctx G) (wrap (a::w) (body t)) (paint c)=Accept tt ->
  ((exists y,returns mode env [] (ctx G) (a::w) (body t) y) <-> within mode (a::w)) /\
  (forall y,returns mode env [] (ctx G) (a::w) (body t) y ->
    residual env E g (a::w) t (A c) y).
Proof.
  intros found checked. destruct (@typed _ _ _ _ found checked) as [ty sc]. split.
  - rewrite (@PolicyTrace.halts mode env [] (ctx G) _ bottom t a w (@bindings G) sc found).
    pose proof (@choice env tr E G parts state _ _ _ found ty) as yes. tauto.
  - intros y. assert (pg:program (ctx G) (body t)) by (exists (length G),bottom,t;auto using bindings).
    rewrite (@PolicyImage.exact mode env [] (ctx G) a w _ y pg found).
    intros [_ obs]. exact (@preserve env tr E G parts state _ _ _ _ found ty obs).
Qed.
End Linked.

Print Assumptions recheck.
Print Assumptions typed.
Print Assumptions reduce.
