(** Actual record operations retain every live worker's claim except
    its own publication, whose caller control becomes idle at invocation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePromiseFineRecordAction SourcePromiseClaimedPhase SourceParallelInstallBody
 SourceInstallReadTicket SourceInstallHeldTicket SourceInstallForeignAvailable SourceInstallPublicationControl
 SourceInstallPublicationArray SourceInstallPublicationArrayValid SourceTypedRefProtocol ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromiseRecordOwnership.
Definition Retains observer action:=match action with SourcePromiseFineRecordAction.Publish actor _=>observer<>actor|_=>True end.
Theorem call observer action cell next event:Retains observer action->SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet cell->
 SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held observer->SourcePromiseFineRecordAction.run action cell=Some(next,event)->SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet next=SourceInstallPublicationControl.Held observer.
Proof.
 destruct action;intros Different Valid Held Call.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(SourceInstallPublicationControl.get SourceParallelInstallBody.Packet owner cell)=Some(next,event))in Call.
   destruct(SourceInstallPublicationControl.get SourceParallelInstallBody.Packet owner cell)as[out|]eqn:Get;[|discriminate].
   injection Call as Equal Event;subst next;rewrite(SourceInstallReadTicket.get SourceParallelInstallBody.Packet cell owner out Get);exact Held.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(SourceInstallPublicationControl.take SourceParallelInstallBody.Packet owner cell)=Some(next,event))in Call.
   destruct(SourceInstallPublicationControl.take SourceParallelInstallBody.Packet owner cell)as[out|]eqn:Take;[|discriminate].
   injection Call as Equal Event;subst next;rewrite(SourceInstallReadTicket.take SourceParallelInstallBody.Packet cell owner out Take);exact Held.
 - change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))(SourceInstallPublicationControl.publish SourceParallelInstallBody.Packet owner packet cell)=Some(next,event))in Call.
   destruct(SourceInstallPublicationControl.publish SourceParallelInstallBody.Packet owner packet cell)as[out|]eqn:Publish;[|discriminate].
   injection Call as Equal Event;subst next;eapply SourceInstallHeldTicket.foreign;[eapply SourceInstallForeignAvailable.write;[exact Different|exact Publish]|exact Valid|exact Held].
 - eapply SourceInstallHeldTicket.foreign;[eapply SourceInstallForeignAvailable.tick;exact Call|exact Valid|exact Held].
Qed.
Theorem indexed observer key records index cell action next event:
 Forall(SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet)records->SourcePromiseClaimedPhase.Owns records observer key->Retains observer action->
 nth_error records index=Some cell->SourcePromiseFineRecordAction.run action cell=Some(next,event)->
 SourcePromiseClaimedPhase.Owns(ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)records index next)observer key.
Proof.
 intros Valid[held[At Ticket]]Foreign Selected Call.
 destruct(Nat.eq_dec key index)as[Same|Different].
 - subst index;assert(Equal:Some held=Some cell).
   { transitivity(nth_error records key);[symmetry;exact At|exact Selected]. }
   injection Equal as SameCell;subst cell.
   exists next;split;[eapply SourceInstallPublicationArray.same;exact At|].
   eapply call;[exact Foreign|eapply SourceInstallPublicationArrayValid.lookup;[exact Valid|exact At]|exact Ticket|exact Call].
 - exists held;split;[rewrite SourceInstallPublicationArray.other by exact Different;exact At|exact Ticket].
Qed.
End SourcePromiseRecordOwnership.
