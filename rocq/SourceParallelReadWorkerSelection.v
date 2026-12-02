(** The literal workerLoop selection expression. A retained continuation
    returns immediately; otherwise the actual nextReady program supplies
    the returned choice and updated cursor. No runtime trace is a premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelReadNextReadyProgram SourceSchedulerNextReadyControl SourceSchedulerWorkerControl
 SourceSchedulerWorkerTrace SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadWorkerSelection.
Section Program.
Context(T:Type).
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Inductive Call:option nat->nat->nat->SourceParallelCallerMachine.State T->
 option nat->nat->nat->SourceParallelCallerMachine.State T->list SourceSchedulerNextReadyControl.Event->Prop:=
 |retained:forall key low high before,Call(Some key)low high before(Some key)low high before[]
 |searched:forall low high before choice outLow outHigh after events,
 SourceParallelReadNextReadyProgram.Runs T ds hash base gate jobs owner
 (SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)before events
 (SourceSchedulerNextReadyControl.mkState outLow outHigh(SourceSchedulerNextReadyControl.Returned choice))after->
 Call None low high before choice outLow outHigh after events.
Definition events(cont:option nat)(search:list SourceSchedulerNextReadyControl.Event):list(SourceSchedulerWorkerControl.Event SourceStats.WStats):=
 SourceSchedulerWorkerControl.Selected SourceStats.WStats::map(SourceSchedulerWorkerControl.ReadyEvent SourceStats.WStats)search.
Definition selected timing cont choice low high:=SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high
 (match choice with Some key=>SourceSchedulerWorkerControl.Take key|None=>SourceSchedulerWorkerControl.Finished end).
Theorem actual(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat)
 cont low high before choice outLow outHigh after search:
 Call cont low high before choice outLow outHigh after search->exists visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run.
 - exists[before];constructor.
 - exact(SourceParallelReadNextReadyProgram.runtime T mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ H).
Qed.
Theorem control(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(parts:nat)
 stride programs prefix cont low high before choice outLow outHigh after search timing:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Call cont low high before choice outLow outHigh after search->
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high SourceSchedulerWorkerControl.Choose)
 (events cont search)(selected timing cont choice outLow outHigh).
Proof.
 intros Prefix Run;destruct Run.
 - apply SourceSchedulerWorkerTrace.continuation.
 - pose proof(SourceParallelReadNextReadyProgram.control T mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ H stride programs prefix Prefix)as Search.
   pose proof(SourceSchedulerWorkerTrace.start SourceStats.WStats(length ds)timing low high _ _ Search)as Worker.
   destruct choice;exact Worker.
Qed.
End Program.
End SourceParallelReadWorkerSelection.
Print Assumptions SourceParallelReadWorkerSelection.actual.
Print Assumptions SourceParallelReadWorkerSelection.control.
