(** Complete literal set(done q) from a reached worker packet in the same
    initialized caller machine. The constructed schedule releases any current
    reference owner, performs the actual swap, consumes its returned value and
    activates the real dependency frame. This is finite progress, not a fairness
    assertion about every schedule. Handshake and release placement follow next. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign
 SourcePromisePublishCall SourcePromisePublishInvokeFrame SourcePromisePublishTicksFrame SourcePromisePublishSwapFrame
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseFineHistory SourceParallelInstallBody
 SourcePromiseClaimAcquired SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceTypedRefAnySwapProgress SourceSchedulerGlobalState SourceSchedulerQueueActorCounterTicks SourceDependencyGraph
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal SourceSchedulerQueueActorRecordReady.
From ConLeche Require Import SourcePromisePublishFootprint.
Unset Implicit Arguments.
Module SourcePromisePublishFinishFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Lemma append before mid after:
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet before mid->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet mid after->
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet before after.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourcePromisePublishCall.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem complete before:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.pending before owner=None->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->
 exists after cell deps old,SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\ SourcePromiseCallerScheduler.pending after owner=None /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))key=Some cell /\ SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inl old) /\ SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Spent /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 nth_error(SourceSchedulerGlobalState.frames SourceParallelInstallBody.Packet(SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler after)))key=
 Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key /\
 SourceSchedulerQueueActorRecordReady.ArrayReady SourceParallelInstallBody.Packet owner(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)) /\ SourcePromisePublishFootprint.Frame before after.
Proof.
 intros Parts Prefix Free Ready.
 destruct(SourcePromisePublishInvokeFrame.complete mode fuel pins ds hash parts base gate jobs owner key packet before Prefix Free Ready)
 as[invoked[first[Invoke[Invoked[At[Pending[Waiting[[actualValue[Good ValidRest]] Frame1]]]]]]]].
 destruct(SourceTypedRefAnySwapProgress.acquire(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet first)owner(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet)actualValue Good Waiting)
 as[events[raw[old[Ticks[Bound[Full Still]]]]]].
 destruct(SourcePromisePublishTicksFrame.history mode fuel pins ds hash parts base gate jobs owner key packet _ _ _ Ticks invoked first
  (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs invoked Invoked)At eq_refl)
 as[middle[value[BeforeSwap[Found[Reference[PendingSame Frame2]]]]]].
 assert(Middle:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)middle).
 { eapply SourcePromiseClaimAcquired.append;[exact Invoked|exact(SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs owner key packet _ _ BeforeSwap)]. }
 set(rawOut:=SourceTypedRefProtocol.mkState(Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))(SourceTypedRefProtocol.replace(SourceTypedRefProtocol.threads raw)owner(SourceTypedRefProtocol.Returned(inl old)))).
 assert(Swap:SourceTypedRefProtocol.tick owner(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet value)=Some(rawOut,SourceTypedRefProtocol.Swapped owner old(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet))).
 { rewrite Reference;unfold SourceTypedRefProtocol.tick;rewrite Still,Full;reflexivity. }
 destruct(SourcePromisePublishSwapFrame.complete mode fuel pins ds hash parts base gate jobs owner key packet middle value rawOut old
  (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs middle Middle)Found Swap)
 as[published[record[deps[Swapped[Stored[Ref[PendingLast[Spent[Row[Frame Frame3]]]]]]]]]].
 assert(PendingPublication:SourcePromiseCallerScheduler.pending published owner=Some key)by(rewrite PendingLast,PendingSame;exact Pending).
 assert(Reply:SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet record)owner=SourceTypedRefProtocol.Returned(inl old)).
 { rewrite Ref;unfold rawOut;cbn[SourceTypedRefProtocol.threads];apply SourceTypedRefProtocol.same. }
 set(after:=SourcePromiseCallerScheduler.resumed published owner).
 assert(Call:SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs owner key packet(SourcePromisePublishCall.state before SourcePromisePublishCall.Begin)(SourcePromisePublishCall.state after SourcePromisePublishCall.Done)).
 { eapply SourcePromisePublishCall.more;[exact Invoke|eapply append;[exact BeforeSwap|]].
   eapply SourcePromisePublishCall.more;[apply SourcePromisePublishCall.interleave;exact Swapped|].
   eapply SourcePromisePublishCall.more;[eapply SourcePromisePublishCall.returned;[exact PendingPublication|exact Stored|exact Reply]|constructor]. }
 assert(Reachable:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromisePublishCall.actual mode fuel pins ds hash parts base gate jobs owner key packet _ _ Call)]. }
 assert(Resumed:SourcePromiseCallerScheduler.pending after owner=None)by(eapply SourcePromisePublishCall.resumed;[exact Call|exact Free]).
 exists after,record,deps,old;split;[exact Call|split;[exact Reachable|split;[exact Resumed|split;[exact Stored|split]]]].
 - rewrite Ref;reflexivity.
 - split;[exact Reply|split;[exact Spent|split;[exact Row|split;[exact Frame|split]]]].
   + eapply SourcePromisePublishCall.packet_exact;[exact Parts|exact Prefix|exact Ready|exact Call|constructor].
   + split;[eapply SourcePromiseCallerScheduler.available;[exact Reachable|exact Resumed]|].
     eapply SourcePromisePublishFootprint.append;[exact Frame1|].
     eapply SourcePromisePublishFootprint.append;[exact Frame2|].
     eapply SourcePromisePublishFootprint.append;[exact Frame3|apply SourcePromisePublishFootprint.resumed].
Qed.
End Program.
End SourcePromisePublishFinishFrame.
