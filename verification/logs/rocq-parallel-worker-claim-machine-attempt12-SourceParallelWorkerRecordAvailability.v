(** Uncompiled draft. The outstanding record-call discipline is derived
    from the same stored worker PCs. TakeBegin therefore has pending=None
    and an available real record reference; no semantic callback or fresh
    independent reference premise is added to its source entry. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourceParallelWorkerClaimMachine.
From ConLeche Require Import SourceParallelWorkerClaimAllocation.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerPhysical.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceInstallRecordState.
From ConLeche Require Import SourceInstallTakeProgress.
From ConLeche Require Import SourceSchedulerQueueActorRecordReady.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceParallelWorkerRecordAvailability.
Definition expected pc:=match pc with
 |SourceParallelWorkerClaimMachine.TakeWaiting _ _ _ _ key=>Some key|_=>None end.
Definition entry value:=match value with
 |None=>None|Some task=>expected(SourceParallelWorkerClaimMachine.workerPC task)end.
Definition Tracked s:=forall actor,
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s)actor=
 entry(SourceParallelWorkerClaimMachine.workers s actor).
Lemma updated_exact s actor value runtime:
 Tracked s->
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller
  (SourceParallelWorkerClaimMachine.updated s actor value runtime))=
 SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s))actor(entry(Some value))->
 Tracked(SourceParallelWorkerClaimMachine.updated s actor value runtime).
Proof.
 intros Before Pending observer;rewrite Pending.
 change(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s))actor(entry(Some value))observer=
 entry(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor value observer)).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceInstallCallerControl.same,SourceParallelWorkerClaimMachine.put_same;reflexivity.
 - rewrite SourceInstallCallerControl.other,SourceParallelWorkerClaimMachine.put_other by exact Different;apply Before.
Qed.
Lemma updated_same s actor old value runtime:
 SourceParallelWorkerClaimMachine.workers s actor=old->Tracked s->entry old=entry(Some value)->
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller
  (SourceParallelWorkerClaimMachine.updated s actor value runtime))=
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s)->
 Tracked(SourceParallelWorkerClaimMachine.updated s actor value runtime).
Proof.
 intros At Before Kind Pending observer;rewrite Pending.
 change(SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s)observer=
 entry(SourceParallelWorkerClaimMachine.put(SourceParallelWorkerClaimMachine.workers s)actor value observer)).
 destruct(Nat.eq_dec observer actor)as[Equal|Different].
 - subst observer;rewrite SourceParallelWorkerClaimMachine.put_same,Before,At;exact Kind.
 - rewrite SourceParallelWorkerClaimMachine.put_other by exact Different;apply Before.
Qed.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Theorem step before actor after:
 SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark before actor after->
 SourceParallelWorkerClaimAllocation.Future before->Tracked before->Tracked after.
Proof.
 intro Run;destruct Run as[s time At|s time lane handles At Inside|s time handles At|
 s actor birth timing key0 low high At|s actor birth timing low high At|
 s actor birth timing cont low high key0 At Missing|
 s actor birth timing cont low high key0 next At Free Physical|
 s actor birth timing cont low high key0 next At Pending Physical|
 s actor birth timing cont low high key0 cell answer At Pending Cell Reply|
 s actor birth timing cont low high key0 answer At|
 s actor birth timing low high raw At Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high answer At Reply|
 s actor birth timing low high previous At Returned Free|
 s actor birth timing low high next At Queue|
 s actor birth timing low high answer At Returned|
 s actor birth timing low high At Inside|
 s actor birth timing low high raw At Empty Invoke|
 s actor birth timing low high raw event At Tick|
 s actor birth timing low high key0 At Reply|
 s actor birth timing low high key0 local cell next At Inside Take Cell Request|
 s actor birth timing low high key0 At Outside Empty|
 s actor birth timing low high key0 cell next event At Cell Tick|
 s actor birth timing low high key0 cell next index answer At Cell Reply];intros Future Before.
 - exact Before.
 - assert(Empty:SourceParallelWorkerClaimMachine.workers s(S lane)=None).
   { unfold SourceParallelWorkerClaimAllocation.Future in Future;rewrite At in Future;apply Future;apply Nat.le_refl. }
   eapply(updated_same s);[exact Empty|exact Before|reflexivity|reflexivity].
 - exact Before.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_exact s);[exact Before|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_exact s);[exact Before|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before|reflexivity|reflexivity].
 - eapply(updated_same s);[exact At|exact Before| |reflexivity];destruct answer;reflexivity.
Qed.
Theorem reachable stride programs actors after:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors after->Tracked after.
Proof.
 intro Run.
 assert(Initial:SourceParallelWorkerClaimAllocation.Future(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs) /\
  Tracked(SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs))
  by(split;intro;reflexivity).
 revert Initial;induction Run as[s|s actor mid actors after First Rest IH];intros[Future Before];[exact Before|].
 apply IH;split.
 - eapply SourceParallelWorkerClaimAllocation.future_step;[exact First|exact Future].
 - eapply step;[exact First|exact Future|exact Before].
Qed.
Theorem begin_free stride programs actors s actor birth timing cont low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.TakeBegin timing cont low high key))->
 SourcePromiseCallerScheduler.pending(SourceParallelWorkerClaimMachine.caller s)actor=None.
Proof.
 intros History At;pose proof(reachable stride programs actors s History actor)as Pending;rewrite At in Pending;exact Pending.
Qed.
Section Semantics.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat).
Theorem begin_progress stride programs actors s actor birth timing cont low high key:
 SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark
  (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs)actors s->
 SourceParallelWorkerClaimMachine.workers s actor=Some(SourceParallelWorkerClaimMachine.task birth
  (SourceParallelWorkerClaimMachine.TakeBegin timing cont low high key))->
 exists after,SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark s actor after /\
 (SourceParallelWorkerClaimMachine.workers after actor=Some(SourceParallelWorkerClaimMachine.task birth
   (SourceParallelWorkerClaimMachine.TakeWaiting timing cont low high key)) \/
  SourceParallelWorkerClaimMachine.workers after actor=Some(SourceParallelWorkerClaimMachine.task birth
   (SourceParallelWorkerClaimMachine.Loop timing None low high))).
Proof.
 intros History At;pose proof(begin_free stride programs actors s actor birth timing cont low high key History At)as Pending.
 destruct(nth_error(SourceParallelWorkerClaimMachine.records s)key)as[cell|]eqn:Cell.
 - pose proof(SourceParallelWorkerClaimMachine.caller_history mode fuel pins ds hash parts base gate jobs sharedId noMark _ _ _ History)as Callers.
   pose proof(SourcePromiseCallerScheduler.available mode fuel pins ds hash parts base gate jobs
    (SourceParallelWorkerClaimMachine.caller s)actor Callers Pending key cell Cell)as Available.
   set(raw:=SourceTypedRefProtocol.update(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)actor
    (SourceTypedRefProtocol.WaitingModify(SourceInstallRecordState.take SourceParallelInstallBody.Packet))).
   assert(Invoke:SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool actor
    (SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take SourceParallelInstallBody.Packet))
    (SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some raw).
   { unfold SourceTypedRefHistory.invoke;destruct Available as[Idle|[answer Returned]];[rewrite Idle|rewrite Returned];reflexivity. }
   set(nextCell:=SourceInstallPublicationControl.kept SourceParallelInstallBody.Packet cell raw).
   assert(Take:SourceInstallPublicationControl.take SourceParallelInstallBody.Packet actor cell=Some nextCell).
   { unfold SourceInstallPublicationControl.take;rewrite Invoke;reflexivity. }
   assert(Action:SourcePromiseFineRecordAction.run(SourcePromiseFineRecordAction.Claim actor)cell=
    Some(nextCell,SourceTypedRefProtocol.Silent)).
   { change(option_map(fun out=>(out,@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool))
      (SourceInstallPublicationControl.take SourceParallelInstallBody.Packet actor cell)=Some(nextCell,@SourceTypedRefProtocol.Silent (SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet) bool)).
     rewrite Take;reflexivity. }
   pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs
    (SourceParallelWorkerClaimMachine.caller s)Callers)as Physical.
   destruct(SourcePromiseConcreteRecordStep.available ds hash base gate jobs(SourceParallelWorkerClaimMachine.scheduler s)
    key cell(SourcePromiseFineRecordAction.Claim actor)nextCell SourceTypedRefProtocol.Silent(proj1 Physical)Cell Action)as[next Actual].
   exists(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth
    (SourceParallelWorkerClaimMachine.TakeWaiting timing cont low high key))
    (SourceParallelWorkerClaimMachine.recorded s actor key(SourcePromiseFineRecordAction.Claim actor)next)).
   split;[eapply SourceParallelWorkerClaimMachine.invoke;[exact At|exact Pending|exact Actual]|left;apply SourceParallelWorkerClaimMachine.put_same].
 - exists(SourceParallelWorkerClaimMachine.updated s actor(SourceParallelWorkerClaimMachine.task birth
    (SourceParallelWorkerClaimMachine.Loop timing None low high))(SourceParallelWorkerClaimMachine.common s)).
   split;[eapply SourceParallelWorkerClaimMachine.missing;[exact At|exact Cell]|right;apply SourceParallelWorkerClaimMachine.put_same].
Qed.
End Semantics.
End Program.
End SourceParallelWorkerRecordAvailability.
