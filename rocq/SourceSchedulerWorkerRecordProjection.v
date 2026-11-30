(** Worker record-control steps project to the actual indexed reference
    operation, or are pure control steps with an unchanged record array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerWorkerRecordControl SourceInstallCallerControl
 SourceInstallInvocationTrace SourceInstallPublicationArray SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerWorkerRecordProjection.
Section Program.
Context(T V:Type)(workers:nat->bool)(n:nat).
Definition refs s:=SourceInstallCallerControl.refs V(SourceSchedulerWorkerRecordControl.calls T V s).
Theorem one s out:SourceSchedulerWorkerRecordControl.Step T V workers n s out->
 refs out=refs s \/ exists event,SourceInstallPublicationArray.Step V(refs s)event(refs out).
Proof.
 intro Run;destruct Run as[s who key before after Worker At Free Lookup Call|s who key before after value Worker At Free Lookup Call|
 s who key event out Environment Free Actual|s key event out Actual|s who key cell answer next Worker At Pending Lookup Reply Control|
 s who key cell old Worker At Pending Lookup Reply|s who key cell reply Environment Pending Lookup Reply|
 s who key next Worker At Free Missing Control|s who event next Worker Free Ordinary Control];try(left;reflexivity).
 - right;exists(key,SourceTypedRefProtocol.Silent);eapply SourceInstallPublicationArray.indexed;[exact Lookup|eapply SourceInstallPublicationControl.claim;exact Call].
 - right;exists(key,SourceTypedRefProtocol.Silent);eapply SourceInstallPublicationArray.indexed;[exact Lookup|eapply SourceInstallPublicationControl.write;exact Call].
 - right;exists(key,event);eapply SourceInstallInvocationTrace.actual;exact Actual.
 - right;exists(key,event);eapply SourceInstallInvocationTrace.actual;exact Actual.
Qed.
End Program.
End SourceSchedulerWorkerRecordProjection.
Print Assumptions SourceSchedulerWorkerRecordProjection.one.
