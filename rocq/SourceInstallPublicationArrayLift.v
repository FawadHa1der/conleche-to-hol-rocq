(** Lift a real selected record call into the shared state array. Every
    other record is preserved, including its outstanding callers. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallPublicationArray SourceInstallPublicationControl ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationArrayLift.
Module A:=SourceInstallPublicationArray.
Module S:=SourceInstallPublicationControl.
Module U:=ExportRoundsSet.
Section Payload.
Context(V:Type).
Theorem complete before events after:S.Runs V before events after->forall refs key,nth_error refs key=Some before->exists out,
 A.Runs V refs(map(fun event=>(key,event))events)out /\ nth_error out key=Some after /\
 (forall other,other<>key->nth_error out other=nth_error refs other).
Proof.
 intro Run;induction Run as[before|before event mid events after Step Tail IH];intros refs key At.
 - exists refs;split;[constructor|split;[exact At|intros;reflexivity]].
 - set(next:=U.set(S.State V)refs key mid).
   assert(Mid:nth_error next key=Some mid)by(eapply A.same;exact At).
   destruct(IH next key Mid)as[out[Run[After Others]]].
   exists out;split;[cbn[map];eapply A.more;[eapply A.indexed;[exact At|exact Step]|exact Run]|split;[exact After|]].
   intros other Different;rewrite Others by exact Different;apply A.other;exact Different.
Qed.
End Payload.
End SourceInstallPublicationArrayLift.
Print Assumptions SourceInstallPublicationArrayLift.complete.
