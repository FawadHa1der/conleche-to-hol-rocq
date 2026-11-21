(** Every actual labelled scheduler counter step admits the reply
    mailbox instrumentation on the same underlying reference. The
    instrumentation adds no reference operation or runtime guard. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerLabelledRef SourceSchedulerReplyMailbox
 SourceSchedulerReplySteps SourceSchedulerReplyPreservation SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplyMirror.
Definition Same counter mailbox:=SourceSchedulerLabelledRef.reference counter=SourceSchedulerReplyMailbox.reference mailbox.
Theorem call counter mailbox owner token out:Same counter mailbox->
 SourceSchedulerLabelledRef.invoke owner token counter=Some out->exists next,
 SourceSchedulerReplyMailbox.invoke owner(match token with Some _=>true|None=>false end)mailbox=Some next /\ Same out next.
Proof.
 intros Equal Run;unfold SourceSchedulerLabelledRef.invoke in Run.
 destruct(SourceTypedRefHistory.invoke nat nat owner(SourceSchedulerLabelledRef.request token)
  (SourceSchedulerLabelledRef.reference counter))as[raw|]eqn:Call;[|discriminate].
 injection Run as Out;subst out.
 unfold SourceSchedulerReplyMailbox.invoke;unfold Same in Equal;rewrite<-Equal.
 destruct token;cbn[SourceSchedulerLabelledRef.request]in Call;
 cbn[SourceSchedulerReplyMailbox.request];rewrite Call;eexists;split;reflexivity.
Qed.
Theorem advance counter mailbox owner out event:Same counter mailbox->
 SourceSchedulerLabelledRef.advance owner counter=Some(out,event)->exists next,
 SourceSchedulerReplyMailbox.advance owner mailbox=Some(next,event) /\ Same out next.
Proof.
 intros Equal Run;unfold SourceSchedulerLabelledRef.advance in Run.
 destruct(SourceTypedRefProtocol.tick owner(SourceSchedulerLabelledRef.reference counter))as[[raw ev]|]eqn:Tick;[|discriminate].
 injection Run as Out Event;subst out event.
 unfold SourceSchedulerReplyMailbox.advance;unfold Same in Equal;rewrite<-Equal,Tick.
 eexists;split;[reflexivity|destruct ev;reflexivity].
Qed.
Theorem step counter mailbox event out:Same counter mailbox->SourceSchedulerLabelledRef.Step counter event out->
 exists next,SourceSchedulerReplySteps.Step mailbox(Some event)None next /\ Same out next.
Proof.
 intros Equal Run;destruct Run as[counter owner token out Call|counter owner event out Tick].
 - destruct(call counter mailbox owner token out Equal Call)as[next[Inv Mirror]].
   exists next;split;[eapply SourceSchedulerReplySteps.call;exact Inv|exact Mirror].
 - destruct(advance counter mailbox owner out event Equal Tick)as[next[Adv Mirror]].
   exists next;split;[eapply SourceSchedulerReplySteps.tick;exact Adv|exact Mirror].
Qed.
Theorem delivery counter mailbox owner next key ready:Same counter mailbox->
 SourceSchedulerReplyMailbox.take owner mailbox=Some(next,(key,ready))->Same counter next.
Proof.
 intros Equal Take;pose proof(SourceSchedulerReplySteps.projection mailbox None(Some(key,ready))next
  (SourceSchedulerReplySteps.receive mailbox owner next key ready Take))as Frame.
 unfold Same in *;rewrite<-Frame;exact Equal.
Qed.
Theorem history counter mailbox events out:SourceSchedulerLabelledRef.Runs counter events out->Same counter mailbox->
 exists next,SourceSchedulerReplySteps.Runs mailbox events[]next /\ Same out next.
Proof.
 intro Run;revert mailbox;induction Run as[counter|counter event mid events out First Rest IH];intros mailbox Equal.
 - exists mailbox;split;[constructor|exact Equal].
 - destruct(step counter mailbox event mid Equal First)as[next[One Mirror]].
   destruct(IH next Mirror)as[last[Tail Last]];exists last;split;[|exact Last].
   eapply SourceSchedulerReplySteps.more with(event:=Some event)(receipt:=None);[exact One|exact Tail].
Qed.
Theorem initialized count:Same(SourceSchedulerLabelledRef.initial count)(SourceSchedulerReplyMailbox.initial count).
Proof. reflexivity. Qed.
End SourceSchedulerReplyMirror.
Print Assumptions SourceSchedulerReplyMirror.history.
Print Assumptions SourceSchedulerReplyMirror.delivery.
