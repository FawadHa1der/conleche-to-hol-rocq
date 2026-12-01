(** An actual tryTake invocation replaces its caller phase with the
    waiting modify phase; an earlier successful reply cannot survive it. *)
From ConLeche Require Import SourceInstallPublicationControl SourceInstallRecordState
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceInstallTakeWaiting.
Theorem invoked (A:Type) owner before after:
 SourceInstallPublicationControl.take A owner before=Some after->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference A after)owner=
 SourceTypedRefProtocol.WaitingModify(SourceInstallRecordState.take A).
Proof.
 unfold SourceInstallPublicationControl.take.
 destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool owner
  (SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))
  (SourceInstallPublicationControl.reference A before))as[raw|]eqn:Call;[|discriminate].
 intro Result;injection Result as Equal;subst after.
 exact(SourceTypedRefThreadFrames.invoke_owner(SourceInstallRecordState.RecordState A)bool
  (SourceInstallPublicationControl.reference A before)owner
  (SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))raw Call).
Qed.
End SourceInstallTakeWaiting.
