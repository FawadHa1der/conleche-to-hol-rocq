(** Finite real typed-reference ticks return the literal peek or claim
    answer, including completion of an existing holder when necessary.
    This is an existence/progress result, without a fairness assertion. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseRecordCall SourcePromiseRecordCommand SourceParallelInstallBody
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceTypedRefGetProgress SourceTypedRefAnyModifyProgress.
Unset Implicit Arguments.
Module SourcePromiseRecordProtocol.
Inductive Reply owner:SourcePromiseRecordCall.Command->SourceTypedRefProtocol.State(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool->SourcePromiseRecordCall.Result->Prop:=
 |peek:forall s value,SourceTypedRefProtocol.threads s owner=SourceTypedRefProtocol.Returned(inl value)->Reply owner SourcePromiseRecordCall.Peek s(SourcePromiseRecordCall.Peeked(SourceInstallRecordState.peek SourceParallelInstallBody.Packet value))
 |take:forall s answer,SourceTypedRefProtocol.threads s owner=SourceTypedRefProtocol.Returned(inr answer)->Reply owner SourcePromiseRecordCall.Take s(SourcePromiseRecordCall.Taken answer).
Theorem complete command owner s value:
 SourceTypedRefProtocol.Good value s->SourceTypedRefProtocol.threads s owner=SourceTypedRefHistory.waiting(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool(SourcePromiseRecordCommand.operation command)->exists events out answer,
 SourceTypedRefTickRuns.Runs(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool s events out /\ Reply owner command out answer.
Proof.
 destruct command;intros Good Waiting.
 - destruct(SourceTypedRefGetProgress.complete(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool s owner value Good Waiting)as[events[out[actual[Run[Bound Returned]]]]].
   exists events,out,(SourcePromiseRecordCall.Peeked(SourceInstallRecordState.peek SourceParallelInstallBody.Packet actual));split;[exact Run|constructor;exact Returned].
 - destruct(SourceTypedRefAnyModifyProgress.complete(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool s owner(SourceInstallRecordState.take SourceParallelInstallBody.Packet)value Good Waiting)as[prefix[out[actual[Run[Bound Returned]]]]].
   eexists;exists out,(SourcePromiseRecordCall.Taken(fst(SourceInstallRecordState.take SourceParallelInstallBody.Packet actual)));split;[exact Run|constructor;exact Returned].
Qed.
End SourcePromiseRecordProtocol.
