(** Source installation control at actual reference release points.
    A successful tryTake supplies its caller's installation permission;
    publication consumes it once when the caller issues set(done q).
    Result computation and promise signaling are stuttering control steps
    to be connected by the complete worker projection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceInstallRecordState
 SourceInstallClaimHistory SourceTypedRefSwapShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallPublicationControl.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module R:=SourceInstallRecordState.
Module C:=SourceInstallClaimHistory.
Inductive Ticket:=Unclaimed|Held(owner:nat)|Publishing(owner:nat)|Spent.
Section Payload.
Context(A:Type).
Local Abbreviation Value:=(R.RecordState A).
Definition Ref:=P.State Value bool.
Record State:=mkState{reference:Ref;ticket:Ticket;completed:list nat}.
Definition initial:=mkState(P.initial(R.Free A))Unclaimed[].
Definition kept s raw:=mkState raw(ticket s)(completed s).
Definition get owner s:=option_map(kept s)(H.invoke Value bool owner H.Get(reference s)).
Definition take owner s:=option_map(kept s)(H.invoke Value bool owner(H.ModifyGet(R.take A))(reference s)).
Definition publish owner q s:=match ticket s with
 |Held who=>if who=?owner then
   option_map(fun raw=>mkState raw(Publishing owner)(completed s))
    (H.invoke Value bool owner(H.Swap(R.Done A q))(reference s))else None
 |_=>None end.
Definition observed s raw(event:P.Event Value bool):=match event with
 |P.Modify owner _ true _=>mkState raw(Held owner)(completed s)
 |P.Swapped owner _ _=>mkState raw Spent(owner::completed s)
 |_=>kept s raw end.
Definition advance owner s:=match P.tick owner(reference s)with
 |None=>None|Some(raw,event)=>Some(observed s raw event,event)end.
Definition Aligned s:=forall owner value,P.threads(reference s)owner=P.WaitingSwap value->ticket s=Publishing owner.
Definition Ledger s:=match ticket s with Spent=>exists owner,completed s=[owner]|_=>completed s=[]end.
Definition Valid s:=exists value,P.Good value(reference s) /\ C.Safe A(reference s) /\
 (ticket s<>Unclaimed->value<>R.Free A) /\ Aligned s /\ Ledger s.
Inductive Step:State->P.Event Value bool->State->Prop:=
 |read:forall s owner out,get owner s=Some out->Step s P.Silent out
 |claim:forall s owner out,take owner s=Some out->Step s P.Silent out
 |write:forall s owner q out,publish owner q s=Some out->Step s P.Silent out
 |tick:forall s owner out event,advance owner s=Some(out,event)->Step s event out.
Inductive Runs:State->list(P.Event Value bool)->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s event mid events out,Step s event mid->Runs mid events out->Runs s(event::events)out.
Theorem initialized:Valid initial.
Proof.
 exists(R.Free A);split;[apply P.initial_good|split;[intro;exact I|split]].
 - intro Different;exfalso;apply Different;reflexivity.
 - split;[intros owner value At;discriminate|reflexivity].
Qed.
End Payload.
End SourceInstallPublicationControl.
Print Assumptions SourceInstallPublicationControl.initialized.
