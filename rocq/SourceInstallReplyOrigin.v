(** Even an old retained completed read reply comes from an actual
    publication in initialized record control. No current-cell-value
    premise or freshness of that reply is needed. *)
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationHistory SourceInstallClaimHistory
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistoryReply SourceInstallDoneOrigin SourceInstallReadOrigin.
Unset Implicit Arguments.
Module SourceInstallReplyOrigin.
Theorem initialized(V:Type)packet events out observer:
 SourceInstallPublicationControl.Runs V(SourceInstallPublicationControl.initial V)events out->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V out)observer=SourceTypedRefProtocol.Returned(inl(SourceInstallRecordState.Done V packet))->
 SourceInstallDoneOrigin.Produced V packet events.
Proof.
 intros Run Reply.
 destruct(SourceInstallPublicationHistory.preserved V _ events out Run(SourceInstallPublicationControl.initialized V))as[Valid[Control Length]].
 destruct(SourceInstallClaimHistory.history V _ events _ Control ltac:(intro;exact I))as[Trace[Safe Allowed]].
 destruct(SourceTypedRefHistoryReply.history(SourceInstallRecordState.RecordState V)bool _ events _ Trace observer(SourceInstallRecordState.Done V packet)Reply)as[Old|[event[Member Released]]];[discriminate|].
 eapply SourceInstallReadOrigin.initialized;[exact Run|exists event;split;[exact Member|]].
 destruct Released as[Read|[next Swap]];subst event;reflexivity.
Qed.
End SourceInstallReplyOrigin.
Print Assumptions SourceInstallReplyOrigin.initialized.
