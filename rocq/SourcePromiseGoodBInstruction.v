(** Actual goodB slot reads and packet formation after resolution.
    Every argument is obtained from the executed source lookup or the
    reached worker result; the shared promise array is unchanged. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseClaimedPhase SourcePromiseSlotProgram
 SourcePromiseProtocol SourceDeferredPromiseLookup SourceDiagnosticInstallPacket.
Unset Implicit Arguments.
Module SourcePromiseGoodBInstruction.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts key:nat)(result:SourcePromiseFinePhase.Result).
Inductive Step(states:list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)):
 SourcePromiseFinePhase.Phase->SourcePromiseFinePhase.Phase->Prop:=
 |read:forall index continuation answer,SourceDeferredPromiseLookup.slot states index=Some answer->
   Step states(SourcePromiseFinePhase.GoodB key result(SourcePromiseSlotProgram.read bool index continuation))
    (SourcePromiseFinePhase.GoodB key result(continuation answer))
 |packet:forall good,Step states(SourcePromiseFinePhase.GoodB key result(SourcePromiseSlotProgram.ret bool good))
   (SourcePromiseFinePhase.Ready key(SourceDiagnosticInstallPacket.make key result good)).
Theorem actual states before after:Step states before after->forall owner,
 SourcePromiseFinePhase.Step mode fuel pins ds hash parts owner states before states after.
Proof.
 intro Run;destruct Run;intro owner;[eapply SourcePromiseFinePhase.slot;exact H|apply SourcePromiseFinePhase.packet].
Qed.
Theorem claimed records owner states before after:Step states before after->
 SourcePromiseClaimedPhase.Step mode fuel pins ds hash parts records owner states before states after.
Proof. intro Run;split;[exact(actual states before after Run owner)|destruct Run;exact I]. Qed.
End Program.
End SourcePromiseGoodBInstruction.
