(** A list of trials for which the same budget suffices after any
    hit, or after a full round of misses. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.
From Joint Require Import GroupTrace.
From Joint Require GroupLower GroupUpper GroupProbe PairMask PairTrace PairUpper.
From Joint Require Import GroupBinary.
From Joint Require Import GroupUniform.
From Joint Require Import GroupPartition.
From Joint Require GroupOptimum GroupBatch.
From Joint Require GroupSixUpper.
From Joint Require Import SpillProbe.

Definition wins p n (P:list bool -> Prop) :=
  exists t:strategy n, forall w, P w -> execute p t w=w.

Lemma weaken p m n (P Q:list bool -> Prop) : m<=n -> wins p m P ->
  (forall w, Q w -> P w) -> wins p n Q.
Proof.
  intros le [t ok] sub. replace n with (n-m+m) by lia.
  exists (GroupOptimum.idle _ t). intros w good. rewrite GroupOptimum.ignored. auto.
Qed.

Definition event p (trial:list bool -> ShapeBase.tree) f
    (flag:result environment -> bool) z w :=
  flag (reply_at p w opaque (trial z) true f)=true.

Lemma sweep p trial f flag n ps (P:list bool -> Prop) :
  (forall z, In z ps -> wins p n (fun w => P w /\ event p trial f flag z w)) ->
  wins p n (fun w => P w /\ forall z, In z ps -> ~event p trial f flag z w) ->
  wins p (length ps+n) P.
Proof.
  revert P. induction ps as [|z zs ih];intros P hit last.
  - eapply weaken;[cbn;apply le_n|exact last|].
    intros w good. split;[exact good|intros a bad;contradiction].
  - pose (askz:=event p trial f flag z).
    destruct (hit z (or_introl eq_refl)) as [yes yes_ok].
    assert (rest : wins p (length zs+n) (fun w => P w /\ ~askz w)).
    { apply ih.
      - intros a mem. eapply weaken;[apply le_n|exact (hit a (or_intror mem))|]. intros w [[pw _] e]. auto.
      - eapply weaken;[apply le_n|exact last|]. intros w [[pw miss] all]. split;[exact pw|].
        intros a [<-|mem];[exact miss|apply all,mem]. }
    destruct rest as [no no_ok].
    exists (ask opaque (trial z) true f (fun r =>
      if flag r then GroupOptimum.idle (length zs) yes else no)).
    intros w good. cbn [execute].
    destruct (flag (reply_at p w opaque (trial z) true f)) eqn:e.
    + rewrite GroupOptimum.ignored. apply yes_ok. split;assumption.
    + apply no_ok. unfold askz,event. split;[assumption|congruence].
Qed.

Lemma exact_test p n z w : length w=n ->
  (event p (hide p) (12+n+p) ShapeTwo.accepted z w <-> w=z).
Proof.
  intros <-. unfold event. rewrite <-(@reveals p w z (12+length w+p) ltac:(lia)).
  destruct (reply_at p w opaque (hide p z) true (12+length w+p));cbn [ShapeTwo.accepted].
  - split;[eauto|reflexivity].
  - split;[discriminate|intros [out bad];discriminate].
  - split;[discriminate|intros [out bad];discriminate].
Qed.

Lemma test_list p m n ps (P:list bool -> Prop) : (forall w, P w -> length w=n) ->
  wins p m (fun w => P w /\ ~In w ps) -> wins p (length ps+m) P.
Proof.
  intros len rest. apply (@sweep p (hide p) (12+n+p) ShapeTwo.accepted).
  - intros z mem. exists (PairUpper.keep p m z). intros w [good yes].
    rewrite PairUpper.retained. symmetry. now apply (@exact_test p n z w (len w good)).
  - eapply weaken;[apply le_n|exact rest|].
    intros w [good no]. split;[exact good|].
    intro inside. apply (no w inside). now apply (@exact_test p n w w (len w good)).
Qed.

Lemma round p k i r ps n (P:list bool -> Prop) : (forall z, In z ps -> length z=k) ->
  (forall z, In z ps -> wins p n (fun w => P w /\ probe p (stem z i) r w)) ->
  wins p n (fun w => P w /\ forall z, In z ps -> ~probe p (stem z i) r w) ->
  wins p (length ps+n) P.
Proof.
  intros sized hit last.
  pose (trial:=fun z => hide p (stem z i++repeat true (S r))).
  assert (eq : forall z w, In z ps ->
    (event p trial (k+i+r+6) ShapeTwo.flag z w <-> probe p (stem z i) r w)).
  { intros z w mem. unfold event,trial,probe,stem. rewrite length_app,repeat_length,sized by assumption.
    apply PairUpper.flag_true. }
  apply (@sweep p trial (k+i+r+6) ShapeTwo.flag).
  - intros z mem. eapply weaken;[apply le_n|exact (hit z mem)|].
    intros w [good ans]. split;[exact good|now apply eq].
  - eapply weaken;[apply le_n|exact last|].
    intros w [good no]. split;[exact good|]. intros z mem h.
    apply (no z mem). now apply eq.
Qed.

Print Assumptions weaken.
Print Assumptions sweep.
Print Assumptions exact_test.
Print Assumptions test_list.
Print Assumptions round.
