(** A reference operation changes only its caller's phase. An actual
    modify release installs precisely the returned reply in that phase;
    a returned caller cannot advance the operation a second time. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory.
Unset Implicit Arguments.
Module SourceTypedRefThreadFrames.
Import SourceTypedRefProtocol.
Section Values.
Context(V R:Type).
Theorem invoke_other(s:State V R)owner op out:
 SourceTypedRefHistory.invoke V R owner op s=Some out->forall who,who<>owner->threads out who=threads s who.
Proof.
 unfold SourceTypedRefHistory.invoke;destruct(threads s owner)as[| |f|v copied|f v|answer|value];try discriminate;
 intro Run;injection Run as Out;subst out;intros who Different;unfold update;cbn[threads];apply other;exact Different.
Qed.
Theorem invoke_owner(s:State V R)owner op out:
 SourceTypedRefHistory.invoke V R owner op s=Some out->threads out owner=SourceTypedRefHistory.waiting V R op.
Proof.
 unfold SourceTypedRefHistory.invoke;destruct(threads s owner)as[| |f|v copied|f v|answer|value];try discriminate;
 intro Run;injection Run as Out;subst out;unfold update;cbn[threads];apply same.
Qed.
Theorem tick_other(s:State V R)owner out event:tick owner s=Some(out,event)->
 forall who,who<>owner->threads out who=threads s who.
Proof.
 unfold tick;destruct(threads s owner)as[| |f|v copied|f v|answer|value];try discriminate.
 - destruct(cell s);intro Run;injection Run as Out Event;subst out event;intros who Different;
   cbn[threads];apply other||reflexivity;exact Different.
 - destruct(cell s);intro Run;injection Run as Out Event;subst out event;intros who Different;
   cbn[threads];apply other||reflexivity;exact Different.
 - destruct copied;intro Run;injection Run as Out Event;subst out event;intros who Different;
   unfold update;cbn[threads];apply other;exact Different.
 - intro Run;injection Run as Out Event;subst out event;intros who Different;cbn[threads];apply other;exact Different.
 - destruct(cell s);intro Run;injection Run as Out Event;subst out event;intros who Different;
   cbn[threads];apply other||reflexivity;exact Different.
Qed.
Theorem modify_reply(s:State V R)owner out who old answer next:tick owner s=Some(out,Modify who old answer next)->
 who=owner /\ threads out owner=Returned(inr answer).
Proof.
 unfold tick;destruct(threads s owner)as[| |f|v copied|f v|reply|value];try discriminate;
 try(destruct(cell s);discriminate);try(destruct copied;discriminate).
 intro Run;injection Run as Out Who Old Answer Next;subst out who old answer next;split;[reflexivity|cbn[threads];apply same].
Qed.
Theorem returned(s:State V R)owner reply:threads s owner=Returned reply->tick owner s=None.
Proof. intro Phase;unfold tick;rewrite Phase;reflexivity. Qed.
End Values.
End SourceTypedRefThreadFrames.
Print Assumptions SourceTypedRefThreadFrames.modify_reply.
