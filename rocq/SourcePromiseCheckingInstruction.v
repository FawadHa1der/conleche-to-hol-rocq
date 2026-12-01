(** The literal workerRes query instructions before promise resolution.
    Reads use the actual deferred lookup reply; this phase changes no promise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFinePhase SourcePromiseClaimedPhase SourcePromiseWorkerProgram
 SourcePromiseQueryProgram SourcePromiseProtocol SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourcePromiseCheckingInstruction.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts key:nat).
Inductive Step(states:list(SourcePromiseProtocol.State SourceDeferredPromiseLookup.Slot)):
 SourcePromiseFinePhase.Phase->SourcePromiseFinePhase.Phase->Prop:=
 |start:forall d,nth_error ds key=Some d->Step states SourcePromiseFinePhase.Idle
   (SourcePromiseFinePhase.Checking key(SourcePromiseWorkerProgram.program mode fuel pins d))
 |constant:forall name continuation answer,
   SourceDeferredPromiseLookup.constant hash(SourcePromiseFinePhase.base ds hash parts)states(SourcePromiseFinePhase.below ds key)name=Some answer->
   Step states(SourcePromiseFinePhase.Checking key(SourcePromiseQueryProgram.constant SourcePromiseFinePhase.Result name continuation))
    (SourcePromiseFinePhase.Checking key(continuation answer))
 |table:forall name continuation answer,
   SourceDeferredPromiseLookup.table hash(SourcePromiseFinePhase.base ds hash parts)states(SourcePromiseFinePhase.below ds key)name=Some answer->
   Step states(SourcePromiseFinePhase.Checking key(SourcePromiseQueryProgram.table SourcePromiseFinePhase.Result name continuation))
    (SourcePromiseFinePhase.Checking key(continuation answer))
 |checked:forall result,Step states(SourcePromiseFinePhase.Checking key(SourcePromiseQueryProgram.ret SourcePromiseFinePhase.Result result))
   (SourcePromiseFinePhase.Resolve key result).
Theorem actual states before after:Step states before after->forall owner,
 SourcePromiseFinePhase.Step mode fuel pins ds hash parts owner states before states after.
Proof.
 intro Run;destruct Run;intro owner.
 - eapply SourcePromiseFinePhase.start;exact H.
 - eapply SourcePromiseFinePhase.constant;exact H.
 - eapply SourcePromiseFinePhase.table;exact H.
 - apply SourcePromiseFinePhase.checked.
Qed.
Theorem claimed records owner states before after:
 SourcePromiseClaimedPhase.Owns records owner key->Step states before after->
 SourcePromiseClaimedPhase.Step mode fuel pins ds hash parts records owner states before states after.
Proof.
 intros Held Run;split;[exact(actual states before after Run owner)|].
 destruct Run;exact Held||exact I.
Qed.
End Program.
End SourcePromiseCheckingInstruction.
