(** Every completed publication preserves readiness of the complete slot
    array. The commit acquisition and self-install wrappers inherit this
    fact, including their already-done and suspended branches. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseReady SourcePromiseSlotsReady SourceDiagnosticPromiseView
 SourceDiagnosticClaimedPublication SourceDiagnosticCommitAcquire SourceDiagnosticSelfInstallState
 SourceDiagnosticPromiseConstruction SourceInstallRecordCalls SourceDiagnosticInstallPacket.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticPromiseFrames.
Module V:=SourceDiagnosticPromiseView.
Module I:=SourceDiagnosticClaimedPublication.
Module A:=SourceDiagnosticCommitAcquire.
Module S:=SourceDiagnosticSelfInstallState.
Module R:=SourcePromiseReady.
Definition Ready:=Forall(R.Ready V.Slot).
Theorem initial ds:Ready(fst(S.initial ds)).
Proof. unfold S.initial,SourceDiagnosticPromiseConstruction.initial,SourcePromiseSlots.SourcePromiseSlots.chunk;cbn[fst];apply SourcePromiseSlotsReady.initial. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem publication states next owner k:Ready states->V.publish mode fuel pins ds hash parts states owner k=Some next->Ready next.
Proof. apply SourcePromiseSlotsReady.publish. Qed.
Theorem claimed states taken owner k next stored packet:Ready states->
 I.run mode fuel pins ds hash parts states taken owner k=Some(next,stored,packet)->Ready next.
Proof.
 intros Before;unfold I.run;destruct(V.publish mode fuel pins ds hash parts states owner k)as[out|]eqn:Publish;[|discriminate].
 destruct(SourceInstallRecordCalls.store SourceDiagnosticInstallPacket.Packet owner
  (SourceDiagnosticInstallPublication.SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states out k)taken);[|discriminate].
 intro Run;injection Run as Equal _ _;subst next;exact(publication states out owner k Before Publish).
Qed.
Theorem available states ref owner k next stored packet:Ready states->
 A.fetch mode fuel pins ds hash parts states ref owner k=Some(A.Available next stored packet)->Ready next.
Proof.
 intros Before;unfold A.fetch;destruct(SourceInstallRecordCalls.peek SourceDiagnosticInstallPacket.Packet owner ref)as[[observed[q|]]|];try discriminate.
 - intro Run;injection Run as Equal _ _;subst next;exact Before.
 - destruct(SourceInstallRecordCalls.take SourceDiagnosticInstallPacket.Packet owner observed)as[[taken[|]]|];try discriminate.
   destruct(I.run mode fuel pins ds hash parts states taken owner k)as[[[out target]value]|]eqn:Installed;[|discriminate].
   intro Run;injection Run as Equal _ _;subst next;exact(claimed states taken owner k out target value Before Installed).
Qed.
Theorem step states refs owner k next stored packet:Ready states->
 S.step mode fuel pins ds hash parts owner states refs k=Some(next,stored,packet)->Ready next.
Proof.
 intros Before;unfold S.step;destruct(nth_error refs k)as[ref|];[|discriminate].
 destruct(A.fetch mode fuel pins ds hash parts states ref owner k)as[[out target value|out target]|]eqn:Fetch;try discriminate.
 intro Run;injection Run as Equal _ _;subst next;exact(available states ref owner k out target value Before Fetch).
Qed.
End Program.
End SourceDiagnosticPromiseFrames.
Print Assumptions SourceDiagnosticPromiseFrames.step.
