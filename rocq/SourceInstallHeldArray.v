(** A worker's successful claim ticket survives every indexed foreign
    record call while it computes or waits for inputs. The actual array
    history preserves both reference availability and control validity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallForeignArray SourceInstallForeignAvailable SourceInstallHeldTicket
 SourceInstallPublicationArray SourceInstallPublicationArrayValid SourceInstallPublicationControl SourceSchedulerQueueActorRecordReady.
Unset Implicit Arguments.
Module SourceInstallHeldArray.
Section Payload.
Context(V:Type).
Definition Held who key refs:=exists cell,nth_error refs key=Some cell /\ SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Held who.
Theorem one who key refs event out:SourceInstallForeignArray.Step V who refs event out->Forall(SourceInstallPublicationControl.Valid V)refs->Held who key refs->Held who key out.
Proof.
 intros Step Valid(cell & At & Ticket);destruct Step as[refs index before event after Lookup Actual].
 destruct(Nat.eq_dec key index)as[Equal|Different].
 - subst index;rewrite Lookup in At;injection At as Equal;subst cell.
   exists after;split;[eapply SourceInstallPublicationArray.same;exact Lookup|].
   eapply SourceInstallHeldTicket.foreign;[exact Actual|eapply SourceInstallPublicationArrayValid.lookup;[exact Valid|exact Lookup]|exact Ticket].
 - exists cell;split;[rewrite SourceInstallPublicationArray.other by exact Different;exact At|exact Ticket].
Qed.
Theorem history who key refs events out:SourceInstallForeignArray.Runs V who refs events out->
 Forall(SourceInstallPublicationControl.Valid V)refs->Held who key refs->SourceSchedulerQueueActorRecordReady.ArrayReady V who refs->
 Forall(SourceInstallPublicationControl.Valid V)out /\ Held who key out /\ SourceSchedulerQueueActorRecordReady.ArrayReady V who out.
Proof.
 intro Run;induction Run;intros Valid Ticket Available;[split;[exact Valid|split;assumption]|].
 apply IHRun.
 - eapply SourceInstallPublicationArrayValid.one;[eapply SourceInstallForeignArray.actual;exact H|exact Valid].
 - eapply one;[exact H|exact Valid|exact Ticket].
 - eapply SourceInstallForeignArray.ready;[exact H|exact Available].
Qed.
End Payload.
End SourceInstallHeldArray.
Print Assumptions SourceInstallHeldArray.history.
