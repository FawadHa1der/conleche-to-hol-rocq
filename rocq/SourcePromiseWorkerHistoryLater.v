(** Prefix record histories remain real worker histories in a later
    common promise state. Their publication evidence is preserved. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerHistory SourcePromiseWorkerPacket
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceInstallPublicationArray
 SourceInstallPublicationControl SourceDiagnosticInstallPacket SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseWorkerHistoryLater.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem execution states owner key packet out:
 SourcePromiseWorkerHistory.Execution mode fuel pins ds hash parts states owner key packet->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out->
 SourcePromiseWorkerHistory.Execution mode fuel pins ds hash parts out owner key packet.
Proof.
 intros(start & checked & Actual & Progress) Later;exists start,checked.
 split;[exact Actual|eapply SourcePromiseWorkerPacket.append;eassumption].
Qed.
Theorem call states key cell event next out:
 SourcePromiseWorkerHistory.Call mode fuel pins ds hash parts states key cell event next->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out->
 SourcePromiseWorkerHistory.Call mode fuel pins ds hash parts out key cell event next.
Proof.
 intros Actual Later;destruct Actual.
 - eapply SourcePromiseWorkerHistory.read;exact H.
 - eapply SourcePromiseWorkerHistory.claim;exact H.
 - eapply SourcePromiseWorkerHistory.publish;[eapply execution;eassumption|exact H0].
 - eapply SourcePromiseWorkerHistory.tick;exact H.
Qed.
Theorem step states refs event next out:
 SourcePromiseWorkerHistory.Step mode fuel pins ds hash parts states refs event next->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out->
 SourcePromiseWorkerHistory.Step mode fuel pins ds hash parts out refs event next.
Proof.
 intros Actual Later;destruct Actual.
 eapply SourcePromiseWorkerHistory.indexed;[exact H|eapply call;eassumption].
Qed.
Theorem history states refs events next out:
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts states refs events next->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out->
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts out refs events next.
Proof.
 intro Actual;induction Actual;intro Later.
 - constructor.
 - eapply SourcePromiseWorkerHistory.more;[eapply step;eassumption|apply IHActual;exact Later].
Qed.
Theorem append final refs events mid more out:
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final refs events mid->
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final mid more out->
 SourcePromiseWorkerHistory.Runs mode fuel pins ds hash parts final refs(events++more)out.
Proof.
 intro Actual;induction Actual;intro Tail;cbn[app].
 - exact Tail.
 - eapply SourcePromiseWorkerHistory.more;[exact H|apply IHActual;exact Tail].
Qed.
End Program.
End SourcePromiseWorkerHistoryLater.
