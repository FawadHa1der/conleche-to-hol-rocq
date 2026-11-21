(** CommitLoop's exact peek/claim dispatch. Done packets are read once;
    a free record is claimed and installed by commit; a losing claim
    reaches the waitDone continuation with the record still taken. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticClaimedPublication SourceDiagnosticInstallPublication
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourceInstallRecordCalls SourceInstallRecordState
 SourcePromiseProtocol SourceWorkerSlotPrefix SourceDiagnosticConstructedInstall.
Unset Implicit Arguments.
Module SourceDiagnosticCommitAcquire.
Module I:=SourceDiagnosticClaimedPublication.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourceDiagnosticInstallPacket.
Module R:=SourceInstallRecordCalls.
Module S:=SourceInstallRecordState.
Definition States:=list(SourcePromiseProtocol.State V.Slot).
Definition Ref:=SourceDiagnosticInstallPublication.Ref.
Inductive Outcome:=Available(states:States)(ref:Ref)(packet:P.Packet)|Awaiting(states:States)(ref:Ref).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Definition fetch states ref owner k:=match R.peek P.Packet owner ref with
 |None=>None|Some(observed,Some q)=>Some(Available states observed q)
 |Some(observed,None)=>match R.take P.Packet owner observed with
   |None=>None|Some(taken,false)=>Some(Awaiting states taken)
   |Some(taken,true)=>match I.run mode fuel pins ds hash parts states taken owner k with
     |None=>None|Some(next,stored,q)=>Some(Available next stored q)end end end.
Theorem done states ref owner k q:R.Ready P.Packet(S.Done P.Packet q)ref->exists observed,
 fetch states ref owner k=Some(Available states observed q) /\ R.Ready P.Packet(S.Done P.Packet q)observed.
Proof.
 intro Ready;destruct(R.peek_complete P.Packet owner(S.Done P.Packet q)ref Ready)as[observed[Read Valid]].
 cbn[S.peek]in Read;exists observed;split;[unfold fetch;rewrite Read;reflexivity|exact Valid].
Qed.
Theorem taken states ref owner k:R.Ready P.Packet(S.Taken P.Packet)ref->exists observed,
 fetch states ref owner k=Some(Awaiting states observed) /\ R.Ready P.Packet(S.Taken P.Packet)observed.
Proof.
 intro Ready;destruct(R.peek_complete P.Packet owner(S.Taken P.Packet)ref Ready)as[read[Read Valid]].
 cbn[S.peek]in Read.
 destruct(R.take_complete P.Packet owner(S.Taken P.Packet)read Valid)as[observed[Claim Last]].
 cbn[S.take fst snd]in Claim,Last;exists observed;split;[unfold fetch;rewrite Read,Claim;reflexivity|exact Last].
Qed.
Theorem free states ref owner k:0<parts->k<length ds->
 nth_error states k=Some(SourcePromiseProtocol.initial V.Slot)->
 SourceWorkerSlotPrefix.EqualBefore k(V.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 R.Ready P.Packet(S.Free P.Packet)ref->exists next stored,
 fetch states ref owner k=Some(Available next stored(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k)) /\
 R.Ready P.Packet(S.Done P.Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k))stored /\
 SourceWorkerSlotPrefix.EqualBefore(S k)(V.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 length next=length states /\
 (exists out,nth_error next k=Some out /\ V.read out=Some(SourceDiagnosticWorkerResult.SourceDiagnosticWorkerResult.slotOfRes
    (P.result(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts k)))) /\
 (forall j,j<>k->nth_error next j=nth_error states j).
Proof.
 intros Parts Inside Initial Before Ready.
 destruct(R.peek_complete P.Packet owner(S.Free P.Packet)ref Ready)as[read[Read Valid]].
 cbn[S.peek]in Read.
 destruct(R.take_complete P.Packet owner(S.Free P.Packet)read Valid)as[taken[Claim Taken]].
 cbn[S.take fst snd]in Claim,Taken.
 destruct(I.complete mode fuel pins ds hash parts states taken owner k Parts Inside Initial Before Taken)
 as[next[stored[Installed[Stored[After Rest]]]]].
 exists next,stored;split;[unfold fetch;rewrite Read,Claim,Installed;reflexivity|split;[exact Stored|split;[exact After|exact Rest]]].
Qed.
End Program.
End SourceDiagnosticCommitAcquire.
Print Assumptions SourceDiagnosticCommitAcquire.done.
Print Assumptions SourceDiagnosticCommitAcquire.taken.
Print Assumptions SourceDiagnosticCommitAcquire.free.
