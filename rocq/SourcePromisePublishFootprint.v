(** Publication changes its record and release frame while preserving the
    caller's counter and queue resources, promise array, and commit handshake
    objects. These are derived footprints of the actual instructions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourceSchedulerQueueActorCursorTicks SourcePromiseFineSchedulerExecution SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromisePublishFootprint.
Definition Frame before after:=
 SourceSchedulerQueueActorCursorTicks.Stable SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler before)(SourcePromiseCallerPhysical.scheduler after) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)) /\
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after))=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)).
Lemma same s:Frame s s.
Proof. split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|split;[reflexivity|split;reflexivity]]. Qed.
Lemma append s mid out:Frame s mid->Frame mid out->Frame s out.
Proof.
 intros[A[P[W M]]][B[Q[X N]]];split;[eapply SourceSchedulerQueueActorCursorTicks.stable_trans;eassumption|].
 split;[rewrite Q;exact P|split;[rewrite X;exact W|rewrite N;exact M]].
Qed.
Lemma recorded s action scheduler pending:
 SourceSchedulerQueueActorCursorTicks.Stable SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler s)scheduler->
 Frame s(SourcePromiseCallerScheduler.recorded s action scheduler pending).
Proof. intro Stable;split;[exact Stable|split;[reflexivity|split;reflexivity]]. Qed.
Lemma resumed s owner:Frame s(SourcePromiseCallerScheduler.resumed s owner).
Proof. split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|split;[reflexivity|split;reflexivity]]. Qed.
End SourcePromisePublishFootprint.
