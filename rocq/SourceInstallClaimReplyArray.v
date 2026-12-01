(** A true returned claim in an initialized interleaved record array
    supplies the corresponding caller's held ticket. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallClaimReply SourceInstallPublicationArray SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceInstallClaimReplyArray.
Module A:=SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Section Payload.
Context(V:Type).
Theorem held n events out key cell who:A.Runs V(A.initial V n)events out->nth_error out key=Some cell->
 SourceTypedRefProtocol.threads(S.reference V cell)who=SourceTypedRefProtocol.Returned(inr true)->S.ticket V cell=S.Held who.
Proof.
 intros Run At Reply.
 assert(Inside:key<n).
 { assert(Bound:key<length out)by(apply nth_error_Some;rewrite At;discriminate).
   rewrite(A.length_preserved V _ _ _ Run)in Bound;unfold A.initial in Bound;rewrite repeat_length in Bound;exact Bound. }
 destruct(A.projection V _ _ _ Run key(S.initial V)(A.initial_at V n key Inside))as[after[Found History]].
 rewrite At in Found;injection Found as Equal;subst after;eapply SourceInstallClaimReply.initialized;[exact History|exact Reply].
Qed.
End Payload.
End SourceInstallClaimReplyArray.
