(** Reusable installer-call resources. Their initial values and transfer
    through actual publication and handshake are proved, not supplied afresh
    at each phase boundary. Global scheduler validity is derived separately
    from the same initialized caller execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromisePublishFootprint
 SourceSchedulerPublicationReleaseReady SourceTypedRefGetCall SourceCommitSignalMutex SourceSchedulerMutex
 SourcePromiseSignalInstruction SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceParallelWorkerInitial.
Unset Implicit Arguments.
Module SourcePromiseInstallerResources.
Definition Ready owner s:=
 SourceSchedulerPublicationReleaseReady.Ready SourceParallelInstallBody.Packet owner(SourcePromiseCallerPhysical.scheduler s) /\
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait s) /\
 SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex s) /\ SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex s)=None.
Theorem initialized ds hash base gate jobs owner:Ready owner(SourcePromiseCallerScheduler.initial ds hash base gate jobs).
Proof.
 destruct(SourceParallelWorkerInitial.resources ds hash base gate jobs owner)as[Valid[Records[Release[Wait[Good[Mutex[Finite[Free Unowned]]]]]]]].
 split;[exact Release|split;[exact Wait|split;assumption]].
Qed.
Theorem publication owner before after:SourcePromisePublishFootprint.Frame before after->Ready owner before->Ready owner after.
Proof.
 intros[Stable[Promises[Wait Mutex]]][Release[Available[Free Unowned]]];split.
 - eapply SourceSchedulerPublicationReleaseReady.stable;[exact Stable|exact Release].
 - change(SourcePromiseSignalInstruction.wait after=SourcePromiseSignalInstruction.wait before)in Wait.
   change(SourcePromiseSignalInstruction.mutex after=SourcePromiseSignalInstruction.mutex before)in Mutex.
   rewrite Wait,Mutex;split;[exact Available|split;assumption].
Qed.
Theorem handshake owner before after:Ready owner before->
 SourcePromiseCallerPhysical.scheduler after=SourcePromiseCallerPhysical.scheduler before->
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait after)->
 SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex after)->SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex after)=None->Ready owner after.
Proof. intros[Release Rest]Scheduler Available Free Unowned;split;[rewrite Scheduler;exact Release|split;[exact Available|split;assumption]]. Qed.
End SourcePromiseInstallerResources.
