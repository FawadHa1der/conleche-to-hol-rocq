(** While a caller is suspended, its true claim reply is either retained
    from the preceding state or produced by the actual successful modify
    release. Other callers' invocations cannot create that reply. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceInstallForeignAvailable SourceInstallPublicationControl SourceInstallPublicationTicks
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefModifyReplyEvent.
Unset Implicit Arguments.
Module SourceInstallForeignClaimReply.
Section Payload.
Context(A:Type).
Theorem origin observer s event out:SourceInstallForeignAvailable.Step A observer s event out->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference A out)observer=SourceTypedRefProtocol.Returned(inr true)->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference A s)observer=SourceTypedRefProtocol.Returned(inr true) \/
 exists old next,event=SourceTypedRefProtocol.Modify observer old true next.
Proof.
 intro Run;destruct Run as[s caller out Different Call|s caller out Different Call|
 s caller packet out Different Call|s caller event out Call];intro Reply.
 - unfold SourceInstallPublicationControl.get in Call;destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool caller SourceTypedRefHistory.Get(SourceInstallPublicationControl.reference A s))as[raw|]eqn:Invoke;[|discriminate].
   injection Call as Equal;subst out;left;cbn[SourceInstallPublicationControl.kept SourceInstallPublicationControl.reference]in Reply.
   rewrite(SourceTypedRefThreadFrames.invoke_other(SourceInstallRecordState.RecordState A)bool(SourceInstallPublicationControl.reference A s)caller SourceTypedRefHistory.Get raw Invoke observer Different)in Reply;exact Reply.
 - unfold SourceInstallPublicationControl.take in Call;destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool caller(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))(SourceInstallPublicationControl.reference A s))as[raw|]eqn:Invoke;[|discriminate].
   injection Call as Equal;subst out;left;cbn[SourceInstallPublicationControl.kept SourceInstallPublicationControl.reference]in Reply.
   rewrite(SourceTypedRefThreadFrames.invoke_other(SourceInstallRecordState.RecordState A)bool(SourceInstallPublicationControl.reference A s)caller(SourceTypedRefHistory.ModifyGet(SourceInstallRecordState.take A))raw Invoke observer Different)in Reply;exact Reply.
 - unfold SourceInstallPublicationControl.publish in Call;destruct(SourceInstallPublicationControl.ticket A s)as[|owner|owner|];try discriminate;destruct(owner=?caller);[|discriminate].
   destruct(SourceTypedRefHistory.invoke(SourceInstallRecordState.RecordState A)bool caller(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done A packet))(SourceInstallPublicationControl.reference A s))as[raw|]eqn:Invoke;[|discriminate].
   injection Call as Equal;subst out;left;cbn[SourceInstallPublicationControl.reference]in Reply.
   rewrite(SourceTypedRefThreadFrames.invoke_other(SourceInstallRecordState.RecordState A)bool(SourceInstallPublicationControl.reference A s)caller(SourceTypedRefHistory.Swap(SourceInstallRecordState.Done A packet))raw Invoke observer Different)in Reply;exact Reply.
 - unfold SourceInstallPublicationControl.advance in Call;destruct(SourceTypedRefProtocol.tick caller(SourceInstallPublicationControl.reference A s))as[[raw ev]|]eqn:Tick;[|discriminate].
   injection Call as Equal Event;subst out event;rewrite SourceInstallPublicationTicks.reference_observed in Reply.
   exact(SourceTypedRefModifyReplyEvent.tick(SourceInstallRecordState.RecordState A)bool(SourceInstallPublicationControl.reference A s)caller raw ev observer true Tick Reply).
Qed.
End Payload.
End SourceInstallForeignClaimReply.
