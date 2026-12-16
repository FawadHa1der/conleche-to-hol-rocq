(** The first rejected prepared row. Keep the successful prefix, the
    index before the push, and the actual error from the selected path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourcePins
  CachedState CachedPending CachedInstallDriver SourceValueInstall SourceRecordInstall.
Import ListNotations BlockInstallation CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceFailure.
Local Opaque SourcePins.andPinOk SourceValueInstall.valueStep CachedState.empty.

Definition Reject (imm : Immediate) pre d error :=
  (SourcePins.andPinOk d = false /\ error = CachedPending.AndPinFailure (position pre)) \/
  (SourcePins.andPinOk d = true /\
    exists reason,
      error = CachedPending.CheckFailure reason (position pre) /\
      (SourceValueInstall.valueStep (environment pre) d = Some (inl reason) \/
       (SourceValueInstall.valueStep (environment pre) d = None /\
        imm (environment pre) d CachedState.empty = inl reason))).

Lemma failed imm i fe pend d reason :
  step imm i fe pend d CachedState.empty = inl reason ->
  SourceValueInstall.valueStep fe d = Some (inl reason) \/
  (SourceValueInstall.valueStep fe d = None /\ imm fe d CachedState.empty = inl reason).
Proof.
  intro Run.
  destruct (SourceValueInstall.valueStep fe d) as [r|] eqn:Pick.
  - left. pose proof (SourceValueInstall.serial imm i fe pend d r Pick) as Actual.
    unfold SourceValueInstall.drop in Actual. rewrite Run in Actual.
    destruct r as [other|pair].
    + cbn [SourceValueInstall.attach bind] in Actual.
      injection Actual as Same. subst other. reflexivity.
    + discriminate Actual.
  - right. split; [reflexivity|].
    rewrite (SourceRecordInstall.none imm i fe pend fe d Pick) in Run.
    unfold keep, CachedState.bindC in Run.
    destruct (imm fe d CachedState.empty) as [other|pair] eqn:Cause.
    + cbn [bind] in Run. injection Run as Same. subst other. reflexivity.
    + discriminate Run.
Qed.

Theorem explain imm pre d error :
  declStep imm pre d = inl error -> Reject imm pre d error.
Proof.
  unfold declStep. destruct (SourcePins.andPinOk d) eqn:Pin.
  - destruct (step imm (position pre) (environment pre) (pendingChecks pre) d CachedState.empty)
      as [reason|[[fe ps] s]] eqn:Run; [|discriminate].
    intro Fail. injection Fail as Same. subst error.
    right. split; [exact Pin|]. exists reason. split; [reflexivity|].
    exact (failed _ _ _ _ _ _ Run).
  - intro Fail. injection Fail as Same. subst error. left. exact (conj Pin eq_refl).
Qed.

Lemma first imm ds : forall start error, install imm ds start = inl error ->
  exists i d pre,
    nth_error ds i = Some d /\
    install imm (firstn i ds) start = inr pre /\
    declStep imm pre d = inl error.
Proof.
  induction ds as [|head tail IH]; intros start error Run; cbn [install] in Run.
  - discriminate Run.
  - destruct (declStep imm start head) as [why|next] eqn:Head.
    + injection Run as Same. subst why. exists 0,head,start.
      split; [reflexivity|]. split; [reflexivity|exact Head].
    + destruct (IH next error Run) as (i & d & pre & At & Before & Stop).
      exists (Datatypes.S i),d,pre. split; [exact At|]. split; [|exact Stop].
      cbn [firstn install]. rewrite Head. exact Before.
Qed.

Lemma propagate imm ds : forall i d start pre error,
  nth_error ds i = Some d -> install imm (firstn i ds) start = inr pre ->
  declStep imm pre d = inl error -> install imm ds start = inl error.
Proof.
  induction ds as [|head tail IH]; intros i d start pre error At Before Stop.
  - destruct i; discriminate At.
  - destruct i as [|i].
    + cbn [nth_error] in At. injection At as Same. subst d.
      cbn [firstn install] in Before. injection Before as Same. subst pre.
      cbn [install]. rewrite Stop. reflexivity.
    + cbn [firstn install] in Before. cbn [install].
      destruct (declStep imm start head) as [why|next] eqn:Head; [discriminate Before|].
      exact (IH i d next pre error At Before Stop).
Qed.

Definition FailureAt imm ds i d pre error :=
  nth_error ds i = Some d /\
  install imm (firstn i ds) initial = inr pre /\
  position pre = i /\ declStep imm pre d = inl error /\ Reject imm pre d error.

Theorem failure imm ds error :
  install imm ds initial = inl error <-> exists i d pre, FailureAt imm ds i d pre error.
Proof.
  split.
  - intro Run. destruct (first _ _ _ _ Run) as (i & d & pre & At & Before & Stop).
    assert (Bound : i < List.length ds).
    { apply nth_error_Some. rewrite At. discriminate. }
    pose proof (fold_position _ _ _ _ Before) as Pos.
    rewrite firstn_length, Nat.min_l in Pos by lia.
    exists i,d,pre. split; [exact At|]. split; [exact Before|].
    split; [exact Pos|]. exact (conj Stop (explain _ _ _ _ Stop)).
  - intros (i & d & pre & At & Before & _ & Stop & _).
    exact (propagate _ _ _ _ _ _ _ At Before Stop).
Qed.
End AguaLPendingSourceFailure.
Print Assumptions AguaLPendingSourceFailure.failed AguaLPendingSourceFailure.explain
  AguaLPendingSourceFailure.first AguaLPendingSourceFailure.propagate
  AguaLPendingSourceFailure.failure.
