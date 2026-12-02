(** Actual checking prefixes and result widths survive the scheduler's
    locked-read extension. They are derived from the projected executed
    worker trace, never assumed from the desired checker result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelCallerMachine
 SourceParallelReadGlobalTrace SourcePromiseFineGlobalTrace SourcePromiseFineGlobalInvariant
 SourcePromiseFineInvariant SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourcePromiseFinePhase SourcePromiseCallerEvaluation SourceInstallSkel.
Unset Implicit Arguments.
Module SourceParallelReadEvaluation.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module G:=SourceParallelReadGlobalTrace.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem valid stride programs visits after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits after->
 SourcePromiseFineGlobalInvariant.Valid mode fuel pins ds hash parts(length ds)(G.project T after).
Proof.
 intro Run;destruct(G.initialized T mode fuel pins ds hash parts base gate jobs stride programs visits after Run)as[actual[Global Visited]].
 eapply SourcePromiseFineGlobalTrace.valid;[exact Global|apply SourcePromiseFineGlobalInvariant.initial].
Qed.
Theorem initialized stride programs visits after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits after->forall owner,
 SourcePromiseFineInvariant.Valid mode fuel pins ds hash parts
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(M.caller T after))))owner
 (SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(M.caller T after))owner).
Proof. intros Run owner;exact(proj1(proj2(valid stride programs visits after Run))owner). Qed.
Theorem goodB_width stride programs visits before owner key result residual:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits before->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(M.caller T before))owner=SourcePromiseFinePhase.GoodB key result residual->
 exists d,nth_error ds key=Some d /\ forall constants tables group,result=inr(constants,tables,group)->
 length constants=length(SourceInstallSkel.predictSlots d).
Proof.
 intros Prefix Phase;pose proof(initialized stride programs visits before Prefix owner)as Valid;rewrite Phase in Valid.
 destruct Valid as(computed & published & Checked & Resolved & Reads);eapply SourcePromiseCallerEvaluation.checked_width;exact Checked.
Qed.
End Program.
End SourceParallelReadEvaluation.
Print Assumptions SourceParallelReadEvaluation.goodB_width.
