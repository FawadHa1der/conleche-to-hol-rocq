(** Own resolver instructions mutate promises and worker control only.
    Their actual footprint retains all reusable queue and handshake resources. *)
From ConLeche Require Import SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseCallerScheduler SourcePromiseInstallerResources SourcePromiseCallerPhysical SourcePromiseSignalInstruction.
Unset Implicit Arguments.
Module SourcePromiseResolverFootprint.
Definition Frame before after:=
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body after)=SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body before) /\
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body after)=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body before) /\
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body after)=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body before).
Lemma same s:Frame s s.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma append s mid out:Frame s mid->Frame mid out->Frame s out.
Proof. intros[A[B C]][D[E F]];split;[rewrite D;exact A|split;[rewrite E;exact B|rewrite F;exact C]]. Qed.
Lemma working s owner promises phase:Frame s(SourcePromiseFineSchedulerExecution.working s owner promises phase).
Proof. split;[reflexivity|split;reflexivity]. Qed.
Theorem resources owner before after:
 Frame(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after)->
 SourcePromiseInstallerResources.Ready owner before->SourcePromiseInstallerResources.Ready owner after.
Proof.
 intros[Scheduler[Wait Mutex]][Release[Available[Free Unowned]]].
 unfold SourcePromiseInstallerResources.Ready,SourcePromiseCallerPhysical.SourcePromiseCallerPhysical.scheduler,SourcePromiseSignalInstruction.SourcePromiseSignalInstruction.wait,SourcePromiseSignalInstruction.SourcePromiseSignalInstruction.mutex.
 rewrite Scheduler,Wait,Mutex;split;[exact Release|split;[exact Available|split;assumption]].
Qed.
End SourcePromiseResolverFootprint.
