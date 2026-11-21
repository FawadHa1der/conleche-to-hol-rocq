(** Ghost reply ownership at the actual reference return points. A
    worker's pending reply is delivered once, using its actual Returned
    value; the event index is proof bookkeeping for ready routing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerCountCalls
 SourceSchedulerBlockOwnership.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReplyMailbox.
Record State:=mkState{reference:SourceTypedRefProtocol.State nat nat;
 slots:SourceSchedulerBlockOwnership.Blocks;answers:list bool;delivered:list nat}.
Definition initial count:=mkState(SourceTypedRefProtocol.initial count)(fun _=>(0,0))[][].
Definition request(modify:bool):SourceTypedRefHistory.Request nat nat:=if modify then
 SourceTypedRefHistory.ModifyGet SourceSchedulerCountCalls.decrement else SourceTypedRefHistory.Get.
Definition called s raw owner:=mkState raw(SourceSchedulerBlockOwnership.replace(slots s)owner(0,0))(answers s)(delivered s).
Definition invoke owner modify s:=option_map(fun raw=>called s raw owner)
 (SourceTypedRefHistory.invoke nat nat owner(request modify)(reference s)).
Definition observed s raw(event:SourceTypedRefProtocol.Event nat nat):=match event with
 |SourceTypedRefProtocol.Modify owner _ answer _=>mkState raw
   (SourceSchedulerBlockOwnership.replace(slots s)owner(length(answers s),S(length(answers s))))
   (answers s++[answer=?0])(delivered s)
 |_=>mkState raw(slots s)(answers s)(delivered s)end.
Definition advance owner s:=match SourceTypedRefProtocol.tick owner(reference s)with
 |None=>None|Some(raw,event)=>Some(observed s raw event,event)end.
Definition take owner s:=let '(lo,hi):=slots s owner in if lo<?hi then
 match SourceTypedRefProtocol.threads(reference s)owner with
 |SourceTypedRefProtocol.Returned(inr answer)=>Some(mkState(reference s)
   (SourceSchedulerBlockOwnership.replace(slots s)owner(S lo,hi))(answers s)(lo::delivered s),(lo,answer=?0))
 |_=>None end else None.
Definition Aligned s:=forall owner key,SourceSchedulerBlockOwnership.inside(slots s owner)key->exists answer,
 SourceTypedRefProtocol.threads(reference s)owner=SourceTypedRefProtocol.Returned(inr answer) /\
 nth_error(answers s)key=Some(answer=?0).
Definition Valid s:=SourceSchedulerBlockOwnership.Own(length(answers s))(delivered s)(slots s) /\ Aligned s.
Theorem initialized count:Valid(initial count).
Proof.
 split;[apply SourceSchedulerBlockOwnership.initial|intros owner key[Lower Upper];cbn in Upper;inversion Upper].
Qed.
End SourceSchedulerReplyMailbox.
Print Assumptions SourceSchedulerReplyMailbox.initialized.
