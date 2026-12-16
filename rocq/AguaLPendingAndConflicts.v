(** Split the remaining installation obligation into an actual positive
    canonical comparison disagreeing with source canonicalization, or a
    value/immediate checker rejection at the same installed index.
    Neither a blocked ordinary name nor a wrong parameter count can be
    a separate reason for failure. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax SourceCanon SourcePins BlockInstall CachedState CachedPending CachedInstallDriver
  SourceValueInstall SourceRecordInstall AguaLPreparedSourceRows AguaLPendingReady AguaLPendingSourceFailure
  AguaLPendingRowFailure AguaLPendingAndNames AguaLPendingAndVector
  AguaLPendingAndCompare AguaLPendingAndRows.
Import ListNotations BlockInstallation CachedInstallDriver AguaLPreparedSourceRows.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingAndConflicts.

Local Opaque install preparedDecls SourceValueInstall.valueStep CachedState.empty
  SourcePins.andPin SourcePins.andPinNames SourceCanon.listEqFast.

Lemma pin_error user levels base i d (imm : Immediate) pre :
  AguaLPendingAndRows.AtIndex user levels base i d ->
  declStep imm pre d = inl (CachedPending.AndPinFailure (position pre)).
Proof.
  intros (k & first & pv & pinned & v & fuel & start & values & middle & result & final &
    _ & _ & _ & _ & _ & _ & _ & infos & lower & j & guardStart & checked & ending &
    Same & _ & Hit & Different & _).
  subst d. apply and_first.
  change (negb (AguaLPendingAndVector.named infos) ||
    (Nat.eqb 2 2 && SourceCanon.listEqFast infos SourcePins.andPin) = false).
  rewrite Hit. destruct (SourceCanon.listEqFast infos SourcePins.andPin) eqn:Compare.
  - exfalso. apply Different. exact (proj1 (SourceCanon.listEqFast_spec _ _) Compare).
  - reflexivity.
Qed.

Local Opaque SourcePins.andPinOk.
Lemma check_error (imm : Immediate) pre d reason :
  SourcePins.andPinOk d = true ->
  (SourceValueInstall.valueStep (environment pre) d = Some (inl reason) \/
   (SourceValueInstall.valueStep (environment pre) d = None /\
    imm (environment pre) d CachedState.empty = inl reason)) ->
  declStep imm pre d = inl (CachedPending.CheckFailure reason (position pre)).
Proof.
  intros Pin [Value|[Value ImmediateError]]; unfold declStep; rewrite Pin.
  - pose proof (SourceValueInstall.serial imm (position pre) (environment pre)
      (pendingChecks pre) d _ Value) as Reply.
    unfold SourceValueInstall.drop in Reply.
    destruct (step imm (position pre) (environment pre) (pendingChecks pre) d CachedState.empty)
      as [other|[[fe ps] st]].
    + cbn [SourceValueInstall.attach bind] in Reply. injection Reply as Same.
      subst other. reflexivity.
    + discriminate Reply.
  - rewrite (SourceRecordInstall.none imm (position pre) (environment pre)
      (pendingChecks pre) (environment pre) d Value).
    unfold keep, CachedState.bindC. rewrite ImmediateError. reflexivity.
Qed.

Local Opaque declStep.

Definition Residual user levels base (imm : Immediate) error :=
  exists i d pre,
    nth_error (preparedDecls user) i = Some d /\
    install imm (firstn i (preparedDecls user)) initial = inr pre /\
    position pre = i /\
    AguaLPendingRowFailure.Reached user levels base i d /\
    ((error = CachedPending.AndPinFailure i /\ AguaLPendingAndRows.AtIndex user levels base i d) \/
     (SourcePins.andPinOk d = true /\
      exists reason, error = CachedPending.CheckFailure reason i /\
        (SourceValueInstall.valueStep (environment pre) d = Some (inl reason) \/
         (SourceValueInstall.valueStep (environment pre) d = None /\
          imm (environment pre) d CachedState.empty = inl reason)))).

Theorem conflict input user levels base m count imm error :
  AguaLPendingReady.Prepared input user levels base m count ->
  (install imm (preparedDecls user) initial = inl error <->
    Residual user levels base imm error).
Proof.
  intro Ready. split.
  - intro Fail.
    destruct (proj1 (AguaLPendingRowFailure.conflict _ _ _ _ _ _ _ _ Ready) Fail)
      as (i & d & pre & (Here & Before & Position & Stop & Reject) & Machine).
    exists i,d,pre. split; [exact Here|]. split; [exact Before|].
    split; [exact Position|]. split; [exact Machine|].
    destruct Reject as [[Pin Err]|[Pin (reason & Err & Why)]].
    + left. rewrite Position in Err. split; [exact Err|].
      exact (AguaLPendingAndRows.prepared _ _ _ _ _ _ _ _ Ready Here Pin).
    + right. split; [exact Pin|]. exists reason. rewrite Position in Err. exact (conj Err Why).
  - intros (i & d & pre & Here & Before & Position & _ & Case).
    apply (AguaLPendingSourceFailure.propagate imm (preparedDecls user) i d initial pre error Here Before).
    destruct Case as [[Err Site]|[Pin (reason & Err & Why)]]; rewrite Err, <- Position.
    + exact (pin_error _ _ _ _ _ imm pre Site).
    + exact (check_error imm pre d reason Pin Why).
Qed.

Theorem installed input user levels base m count imm :
  AguaLPendingReady.Prepared input user levels base m count ->
  ((forall error, ~ Residual user levels base imm error) <->
   exists p, install imm (preparedDecls user) initial = inr p).
Proof.
  intro Ready. split.
  - intro No. destruct (install imm (preparedDecls user) initial) as [error|p] eqn:Result.
    + exfalso. apply (No error). exact (proj1 (conflict _ _ _ _ _ _ _ error Ready) Result).
    + exists p. reflexivity.
  - intros (p & Done) error Fail.
    pose proof (proj2 (conflict _ _ _ _ _ _ _ error Ready) Fail) as Result.
    rewrite Done in Result. discriminate.
Qed.
End AguaLPendingAndConflicts.

Print Assumptions
  AguaLPendingAndNames.pinned
  AguaLPendingAndNames.tested
  AguaLPendingAndNames.ordinary
  AguaLPendingAndVector.name
  AguaLPendingAndVector.unseen
  AguaLPendingAndCompare.compare_yes
  AguaLPendingAndCompare.guard_yes
  AguaLPendingAndRows.action
  AguaLPendingAndRows.prepared
  AguaLPendingAndConflicts.conflict
  AguaLPendingAndConflicts.installed.
