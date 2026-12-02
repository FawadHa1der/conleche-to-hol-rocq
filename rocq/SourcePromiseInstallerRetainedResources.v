(** Retained release-head resources, before worker selection or commit
    deferral. Unlike the reusable empty-buffer installer entry, these account
    for the exact optional ready item returned by the source release. *)
From ConLeche Require Import SourcePromiseCallerPhysical SourcePromiseInstallerResources
 SourceSchedulerPublicationRetained SourceSchedulerPublicationReleaseReady SourceParallelInstallBody
 SourceTypedRefGetCall SourceCommitSignalMutex SourceSchedulerMutex SourcePromiseSignalInstruction.
Unset Implicit Arguments.
Module SourcePromiseInstallerRetainedResources.
Definition Ready owner next s:=
 SourceSchedulerPublicationRetained.Ready SourceParallelInstallBody.Packet owner next(SourcePromiseCallerPhysical.scheduler s) /\
 SourceTypedRefGetCall.Available nat unit owner(SourcePromiseSignalInstruction.wait s) /\
 SourceCommitSignalMutex.Free owner(SourcePromiseSignalInstruction.mutex s) /\ SourceSchedulerMutex.owner(SourcePromiseSignalInstruction.mutex s)=None.
Theorem empty owner s:Ready owner None s->SourcePromiseInstallerResources.Ready owner s.
Proof.
 intros[[Counters Actor Phase Buffer Mutex]Rest];split;[constructor;[exact Counters|exists None;exact Actor|exact Phase|exact Buffer|exact Mutex]|exact Rest].
Qed.
End SourcePromiseInstallerRetainedResources.
Print Assumptions SourcePromiseInstallerRetainedResources.empty.
