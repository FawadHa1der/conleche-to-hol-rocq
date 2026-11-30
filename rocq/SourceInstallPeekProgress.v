(** peekDone performs a fresh actual get even with an in-flight holder.
    Its result comes from the retained read reply, and the complete
    reference execution is lifted into the publication-ticket protocol. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationControl SourceInstallPublicationTicks
 SourceInstallTakeProgress SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPeekProgress.
Section Payload.
Context(A:Type).
Theorem complete s who:SourceInstallPublicationControl.Valid A s->SourceInstallTakeProgress.Available A who s->exists events out actual,
 SourceTypedRefGetCall.Call(SourceInstallRecordState.RecordState A)bool who(SourceInstallPublicationControl.reference A s)events(SourceInstallPublicationControl.reference A out)actual /\
 SourceInstallPublicationControl.Runs A s(SourceTypedRefProtocol.Silent::map snd events)out /\
 SourceInstallPublicationControl.Valid A out /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference A out)who=SourceTypedRefProtocol.Returned(inl actual).
Proof.
 intros Before Available;pose proof Before as Valid;destruct Valid as(value & Good & Rest).
 destruct(SourceTypedRefGetCall.complete(SourceInstallRecordState.RecordState A)bool who(SourceInstallPublicationControl.reference A s)value Good Available)
 as(events & rawOut & actual & Call & Bound & Ready & Last).
 pose proof Call as Details;destruct Details as(start & Invoke & Ticks & Reply).
 set(mid:=SourceInstallPublicationControl.kept A s start).
 assert(Get:SourceInstallPublicationControl.get A who s=Some mid)by(unfold SourceInstallPublicationControl.get;rewrite Invoke;reflexivity).
 destruct(SourceInstallPublicationTicks.lift A _ _ _ Ticks mid eq_refl)as(out & Run & Reference).
 assert(Whole:SourceInstallPublicationControl.Runs A s(SourceTypedRefProtocol.Silent::map snd events)out).
 { eapply SourceInstallPublicationControl.more;[eapply SourceInstallPublicationControl.read;exact Get|exact Run]. }
 exists events,out,actual;split;[rewrite Reference;exact Call|split;[exact Whole|split]].
 - eapply SourceInstallPublicationTicks.valid;[exact Whole|exact Before].
 - rewrite Reference;exact Reply.
Qed.
End Payload.
End SourceInstallPeekProgress.
Print Assumptions SourceInstallPeekProgress.complete.
