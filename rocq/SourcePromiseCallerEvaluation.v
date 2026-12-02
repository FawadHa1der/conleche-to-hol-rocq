(** Initialized caller executions retain the actual checker prefix.
    In particular, goodB's result width is derived from the executed all-record
    checker, not an assumption about the output or future promise contents. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace SourcePromiseFineGlobalTrace
 SourcePromiseFineGlobalInvariant SourcePromiseFineGlobalExecution SourcePromiseFineInvariant SourcePromiseFinePhase
 SourcePromiseQueryPrefix SourcePromiseQueryProgram SourcePromiseWorkerProgram SourcePromiseWorker SourcePromiseCoreRun
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceParallelInstallBody SourceInstallResultWidth
 SourceInstallSkel SourceRecordInstall SourceDiagnosticRecordInstall.
Unset Implicit Arguments.
Module SourcePromiseCallerEvaluation.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem initialized received:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)received->forall owner,
 SourcePromiseFineInvariant.Valid mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared received)))owner(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared received)owner).
Proof.
 intros Prefix owner.
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Prefix)as[prefix Before].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ Before))as SharedBefore.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs prefix(SourcePromiseCallerScheduler.shared received)SharedBefore)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
  (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 exact(proj1(proj2 Valid)owner).
Qed.
Lemma checked_width states key result:SourcePromiseFineInvariant.Checking mode fuel pins ds hash parts states key(SourcePromiseQueryProgram.ret SourcePromiseFinePhase.Result result)->
 exists d,nth_error ds key=Some d /\ forall constants tables group,result=inr(constants,tables,group)->
 length constants=length(SourceInstallSkel.predictSlots d).
Proof.
 intros(d & start & events & At & Good & Prefix);exists d;split;[exact At|intros constants tables group Result].
 pose proof(SourcePromiseQueryPrefix.finished hash(SourcePromiseFinePhase.base ds hash parts)(SourcePromiseFinePhase.below ds key)SourcePromiseFinePhase.Result _ _ _ _ _ Prefix)as Run.
 pose proof(SourcePromiseWorker.install mode fuel pins hash(SourcePromiseFinePhase.base ds hash parts)(SourcePromiseFinePhase.below ds key)d start events result states states Run Good(SourcePromiseArrayHistory.done SourceDeferredPromiseLookup.Slot states))as Installed.
 eapply SourceInstallResultWidth.diagnostic with(mode:=mode)(fuel:=fuel)(pins:=pins)(fe:=SourcePromiseCoreRun.view hash(SourcePromiseFinePhase.base ds hash parts)states(SourcePromiseFinePhase.below ds key));[reflexivity|rewrite Installed;exact Result].
Qed.
Theorem goodB_width before owner key result residual:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.GoodB key result residual->
 exists d,nth_error ds key=Some d /\ forall constants tables group,result=inr(constants,tables,group)->
 length constants=length(SourceInstallSkel.predictSlots d).
Proof.
 intros Prefix Phase;pose proof(initialized before Prefix owner)as Valid;rewrite Phase in Valid.
 destruct Valid as(computed & published & Checked & Resolved & Reads);eapply checked_width;exact Checked.
Qed.
End Program.
End SourcePromiseCallerEvaluation.
