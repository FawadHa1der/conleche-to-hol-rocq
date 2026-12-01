(** Recover the actual installer body from the literal timed self-install
    trace and carry its returned packet through deferRecord into commit. *)
From ConLeche Require Import Syntax SourcePromiseSelfTimed SourcePromiseInstallBody
 SourcePromisePacketReceipt SourceParallelInstallTimingBody SourceParallelInstallBody
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourcePromiseWorkerHistory.
Unset Implicit Arguments.
Module SourcePromiseSelfReceipt.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem received key packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter final:
 SourcePromiseSelfTimed.Run mode fuel pins ds hash parts base gate jobs key packet s liveBefore selfBefore countersBefore
 t0 ts te t1 out liveAfter selfAfter countersAfter->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->
 SourcePromisePacketReceipt.Receipt mode fuel pins ds hash parts base gate jobs final key packet.
Proof.
 intros(timing & afterGet & getEvents & installed & continuation & setEvents & old & counterEvents & counterValues
 & Clock0 & Get & Timed & Stored & Deferred & Clock1 & Counters)Later.
 pose proof(SourceParallelInstallTimingBody.executed _ _ _ _ _ _ _ _ _ _ _ _ _ _ Timed)as Body.
 destruct Deferred as[Promises Rest].
 eapply(SourcePromisePacketReceipt.installed mode fuel pins ds hash parts base gate jobs final key packet
 (SourceParallelInstallBody.promises s)(SourceParallelInstallBody.scheduler s)
 (SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s)(SourcePromiseSelfTimed.caller liveBefore)
 (SourceParallelInstallBody.promises installed)(SourceParallelInstallBody.scheduler installed)
 (SourceParallelInstallBody.waiting installed)(SourceParallelInstallBody.mutex installed)continuation).
 - exact Body.
 - rewrite Promises in Later;exact Later.
Qed.
Theorem exact key packet s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter final:
 0<parts->SourcePromiseSelfTimed.Run mode fuel pins ds hash parts base gate jobs key packet s liveBefore selfBefore countersBefore
 t0 ts te t1 out liveAfter selfAfter countersAfter->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot(SourceParallelInstallBody.promises out)final->
 packet=SourcePromiseWorkerHistory.expected mode fuel pins ds hash parts final key.
Proof.
 intros Parts Body Later;eapply SourcePromisePacketReceipt.exact;
 [exact Parts|eapply received;[exact Body|exact Later]].
Qed.
End Program.
End SourcePromiseSelfReceipt.
