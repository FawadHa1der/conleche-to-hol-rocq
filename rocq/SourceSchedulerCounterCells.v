(** One actual scheduler count reference with ghost call labels and
    reply ownership. Mailbox operations run on the equal logical copy of
    the same reference; totality proves no extra executable guard. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SourceSchedulerLabelledRef SourceSchedulerReplyMailbox SourceSchedulerReplyMirror
 SourceSchedulerReplySteps SourceSchedulerReplyPreservation SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerCounterCells.
Record Cell:=mkCell{counter:SourceSchedulerLabelledRef.State;mailbox:SourceSchedulerReplyMailbox.State}.
Definition Valid cell:=SourceSchedulerReplyMirror.Same(counter cell)(mailbox cell) /\ SourceSchedulerReplyMailbox.Valid(mailbox cell).
Definition initial value:=mkCell(SourceSchedulerLabelledRef.initial value)(SourceSchedulerReplyMailbox.initial value).
Definition request(owner:nat)token cell:=match SourceSchedulerLabelledRef.invoke owner token(counter cell)with
 |None=>None|Some next=>match SourceSchedulerReplyMailbox.invoke owner(match token with Some _=>true|None=>false end)(mailbox cell)with
  |None=>None|Some mail=>Some(mkCell next mail)end end.
Definition advance owner cell:=match SourceSchedulerLabelledRef.advance owner(counter cell)with
 |None=>None|Some(next,event)=>match SourceSchedulerReplyMailbox.advance owner(mailbox cell)with
  |None=>None|Some(mail,_)=>Some(mkCell next mail,event)end end.
Definition deliver owner cell:=match SourceSchedulerReplyMailbox.take owner(mailbox cell)with
 |None=>None|Some(mail,receipt)=>Some(mkCell(counter cell)mail,receipt)end.
Theorem initialized value:Valid(initial value).
Proof. split;[reflexivity|apply SourceSchedulerReplyMailbox.initialized]. Qed.
Theorem requested owner token cell next:Valid cell->SourceSchedulerLabelledRef.invoke owner token(counter cell)=Some next->
 exists out,request owner token cell=Some out /\ counter out=next /\ Valid out.
Proof.
 intros[Mirror Good]Call;destruct(SourceSchedulerReplyMirror.call(counter cell)(mailbox cell)owner token next Mirror Call)as[mail[Inv Same]].
 exists(mkCell next mail);split;[unfold request;rewrite Call,Inv;reflexivity|split;[reflexivity|split;[exact Same|]]].
 eapply SourceSchedulerReplySteps.invariant;[exact Good|eapply SourceSchedulerReplySteps.call;exact Inv].
Qed.
Theorem advanced owner cell next event:Valid cell->SourceSchedulerLabelledRef.advance owner(counter cell)=Some(next,event)->
 exists out,advance owner cell=Some(out,event) /\ counter out=next /\ Valid out.
Proof.
 intros[Mirror Good]Call;destruct(SourceSchedulerReplyMirror.advance(counter cell)(mailbox cell)owner next event Mirror Call)as[mail[Adv Same]].
 exists(mkCell next mail);split;[unfold advance;rewrite Call,Adv;reflexivity|split;[reflexivity|split;[exact Same|]]].
 eapply SourceSchedulerReplySteps.invariant;[exact Good|eapply SourceSchedulerReplySteps.tick;exact Adv].
Qed.
Theorem delivered owner cell out key ready:Valid cell->deliver owner cell=Some(out,(key,ready))->
 Valid out /\ counter out=counter cell /\
 nth_error(SourceSchedulerReplyMailbox.answers(mailbox cell))key=Some ready /\
 ~In key(SourceSchedulerReplyMailbox.delivered(mailbox cell)).
Proof.
 intros[Mirror Good]Run;unfold deliver in Run.
 destruct(SourceSchedulerReplyMailbox.take owner(mailbox cell))as[[mail[index value]]|]eqn:Take;[|discriminate].
 injection Run as Out Key Ready;subst out index value.
 destruct(SourceSchedulerReplyPreservation.taken(mailbox cell)owner mail key ready Good Take)as[After[Read[Delivered Fresh]]].
 split;[split;[eapply SourceSchedulerReplyMirror.delivery;[exact Mirror|exact Take]|exact After]|split;[reflexivity|split;assumption]].
Qed.
End SourceSchedulerCounterCells.
Print Assumptions SourceSchedulerCounterCells.requested.
Print Assumptions SourceSchedulerCounterCells.delivered.
