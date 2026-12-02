(** Record-call construction needs the physical scheduler invariant and
    actual pending-call discipline. Neither fact requires a history that
    excludes the standalone locked deferred-count read. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourcePromiseFineSchedulerExecution SourceInstallCallerControl SourceInstallTakeProgress SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseRecordReadyInvariant.
Module C:=SourcePromiseCallerScheduler.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Valid s:=SourcePromiseCallerPhysical.Valid ds hash base gate jobs s /\
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet(C.project s).
Theorem one before after:C.Step mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof.
 intros Run[Physical Pending];split.
 - exact(SourcePromiseCallerPhysical.step mode fuel pins ds hash parts base gate jobs before after Run Physical).
 - exact(C.valid_step mode fuel pins ds hash parts base gate jobs before after Run Pending).
Qed.
Theorem history before after:C.Runs mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem available before owner key cell:Valid before->C.pending before owner=None->
 nth_error(SourcePromiseFineSchedulerExecution.records(C.shared before))key=Some cell->
 SourceInstallTakeProgress.Available SourceParallelInstallBody.Packet owner cell.
Proof.
 intros[Physical Pending]Free At;apply(Pending owner key cell At).
 change(C.pending before owner<>Some key);rewrite Free;discriminate.
Qed.
Theorem initialized:Valid(C.initial ds hash base gate jobs).
Proof.
 split;[apply(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs);constructor|apply C.initialized].
Qed.
End Program.
End SourcePromiseRecordReadyInvariant.
Print Assumptions SourcePromiseRecordReadyInvariant.available.
