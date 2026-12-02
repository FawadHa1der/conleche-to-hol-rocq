(** The controlled publication tail leaves the selected worker Idle.
    Release changes only the physical scheduler; no unrelated worker step
    is hidden inside the retained source release call. *)
From ConLeche Require Import Syntax SourcePromiseInstallerControlledTail SourcePromiseCallerScheduler
 SourcePromiseCallerReleaseControlled SourcePromiseCallerAmbient SourcePromiseCallerPhaseFrame SourcePromisePublishPhase
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseInstallerControlledIdle.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Theorem returned before after continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before ->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet ->
 SourcePromiseInstallerControlledTail.Executed mode fuel pins ds hash parts base gate jobs owner key packet before after continuation ->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Idle.
Proof.
 intros Prefix Ready(published & signalled & Publish & Signal & [Control Attached]).
 assert(Workers:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared signalled)).
 { rewrite Attached;reflexivity. }
 rewrite Workers.
 pose proof(SourcePromiseCallerPhaseFrame.signal owner key _ _ Signal)as Same.
 change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared signalled)=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared published))in Same.
 rewrite Same;exact(SourcePromisePublishPhase.finished mode fuel pins ds hash parts base gate jobs owner key packet before published Prefix Ready Publish).
Qed.
End Program.
End SourcePromiseInstallerControlledIdle.
Print Assumptions SourcePromiseInstallerControlledIdle.returned.
