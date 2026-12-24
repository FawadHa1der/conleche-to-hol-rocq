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

From Joint Require Import SeedTyped.
From Joint Require SeedCheck SeedInfer.

From Joint Require SeedEqual SeedBatch SeedAdmit.

From Joint Require Import SeedRetain.

Definition stable env E G z c y :=
  exists v, linked env (length G) v /\ y=raw_term v /\
    VIsDefEq E 0 (telescope G) (view z) (view v) (A c) /\
    forall f,
      (check f env [] (ctx G) y (paint c)=Accept tt <->
        BottomCheck.price (SeedInfer.cost v G) c<=f) /\
      (check_defeq f env [] (ctx G) (raw_term z) y=Accept tt <->
        fst (SeedEqual.forecast G z v)<=f).

Definition behavior env E G z c :=
  VHasType E 0 (telescope G) (view z) (A c) /\
  ((exists f y,whnf f env [] (ctx G) (raw_term z)=Accept y) <->
    within NormalReduction z /\ stop (cost false z)<>unsupported) /\
  (forall f y,whnf f env [] (ctx G) (raw_term z)=Accept y -> stable env E G z c y) /\
  forall mode,
    ((exists y,returns mode env [] (ctx G) z y) <->
      within mode z /\ stop (cost false z)<>unsupported) /\
    (forall y,returns mode env [] (ctx G) z y -> stable env E G z c y).

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Theorem typed z c : linked env (length G) z -> VHasType E 0 g (view z) (A c) ->
  behavior env E G z c.
Proof.
  intros hit ty. assert (post:forall mode y,returns mode env [] (ctx G) z y -> stable env E G z c y).
  { intros mode y run.
    destruct (@preserve env tr E G parts state mode z (A c) y hit ty run)
      as (v & valid & -> & eq). exists v.
    split;[exact valid|]. split;[reflexivity|]. split;[exact eq|].
    intro f. rewrite (@SeedCheck.checking env tr E state G v c f _ valid),
      (@SeedEqual.equality env tr E state G z v f _ _ hit valid).
    pose proof (VIsDefEq_refl_r eq) as red.
    assert (same:VIsDefEqU E 0 (telescope G) (view z) (view v)) by now exists (A c).
    tauto. }
  split;[exact ty|]. split.
  - rewrite <-(@reduction env tr E G parts state NormalReduction z (A c) hit ty).
    split.
    + intros [f [y ok']]. exists y. apply normal. now exists f.
    + intros [y ok']. apply normal in ok' as [f yes]. now exists f,y.
  - split.
    + intros f y run. apply (post NormalReduction). apply normal. now exists f.
    + intro mode. exact (conj (@reduction env tr E G parts state mode z (A c) hit ty) (post mode)).
Qed.
End History.

Theorem checked env tr E G z c f :
  chunks env -> certified env tr E -> linked env (length G) z ->
  (check f env [] (ctx G) (raw_term z) (paint c)=Accept tt <->
   BottomCheck.price (SeedInfer.cost z G) c<=f /\ behavior env E G z c).
Proof.
  intros parts state hit. rewrite (@SeedCheck.checking env tr E state G z c f _ hit).
  split;[intros [le ty];exact (conj le (@typed env tr E G parts state z c hit ty))|].
  intros [le [ty _]]. auto.
Qed.

Lemma member xs i : In i xs -> SeedBatch.price i<=SeedBatch.limit xs.
Proof.
  induction xs as [|j xs ih];cbn [In SeedBatch.limit];[contradiction|].
  intros [<-|hit];[apply Nat.le_max_l|apply Nat.le_trans with (SeedBatch.limit xs);auto using Nat.le_max_r].
Qed.

Theorem admission e xs f out :
  chunks e -> realizable e -> SeedBatch.linked e xs ->
  check_declarations f e (map SeedBatch.request xs)=Accept out ->
  exists tr E,certified out tr E /\
    (forall i,In i xs ->
      let c:=SeedBatch.target i in let z:=SeedBatch.argument i in
      check f out [] empty_context (raw_term z) (paint c)=Accept tt /\
      behavior out E [] z c /\ behavior out E [] (reference i) c) /\
    forall G z c n, linked out (length G) z ->
      (check n out [] (ctx G) (raw_term z) (paint c)=Accept tt <->
       BottomCheck.price (SeedInfer.cost z G) c<=n /\ behavior out E G z c).
Proof.
  intros parts real links run.
  destruct (proj1 (@SeedBatch.replay e xs f out parts links) (conj real run))
    as (_ & [tr [E state]] & _ & enough).
  destruct (@SeedRetain.accepted e xs f out links run) as [_ [all more]].
  specialize (more parts). exists tr,E. split;[exact state|]. split.
  - intros i mem c z.
    destruct (proj1 (Forall_forall _ _) all i mem) as [ref fit].
    destruct (proj1 (Nat.max_lub_iff _ _ _) (Nat.le_trans _ _ _ (@member xs i mem) enough)) as [_ le].
    pose proof (proj2 (@SeedAdmit.local_check out z c f (proj2 ref)) (conj le fit)) as yes.
    split;[exact yes|]. split.
    + exact (proj2 (proj1 (@checked out tr E [] z c f more state (proj2 ref)) yes)).
    + apply (@typed out tr E [] more state _ c ref).
      exact (@SeedDelta.constant out tr E [] state _ _ _ _ (proj1 ref)).
  - intros. now apply (@checked out tr E).
Qed.

Print Assumptions typed.
Print Assumptions checked.
Print Assumptions member.
Print Assumptions admission.
