(** A single source program and mixed operation history for the commit
    suffix. Continuations fix clock/report/stop/counter/output placement;
    each reference/stop command executes its existing concrete protocol.
    Atomic/native refinement and other tasks' program counters remain
    separate. This file does not make a task-termination claim. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDiagnosticParallelCommit SourcePromiseReportedProgram
 SourceParallelPostCommitIO SourceParallelPostCommitControl SourceParallelPostCommitCounterGet
 SourceParallelTaskReport SourceParallelTaskRegistration SourceParallelCommitCatchProgram
 SourceParallelRuntimeStopControlCleanup SourceParallelCallerMachine SourceParallelRuntimeReferences
 SourceParallelRuntimeMixedLive SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall
 SourceIOEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelPostCommitProgram.
Module IO:=SourceIOEffects.
Module C:=SourceParallelPostCommitControl.
Module R:=SourceParallelTaskRegistration.
Module D:=SourceParallelPostCommitIO.
Inductive Program:=
 |Return(value:C.Result)
 |Commit(program:SourcePromiseReportedProgram.Program)(next:SourceDiagnosticParallelCommit.Outcome->Program)
 |Nanos(next:nat->Program)|Millis(next:nat->Program)
 |Register(replacement:R.Report)(next:Program)
 |Stop(resolveAll:bool)(next:Program)
 |Counters(next:list nat->Program)
 |Output(program:IO.Program C.Result).
Definition suffix times gate jobs stride tStart tasks result:=
 Nanos(fun tEnd=>Millis(fun tE=>
 Register(SourceParallelTaskReport.report jobs tStart tEnd tasks)
 (Stop(C.resolveAll result)(Millis(fun tF=>
 if 0<?stride then Counters(fun counters=>
 Output(D.finish times gate tE tF counters(SourceDiagnosticParallelCommit.public result)))
 else Return(SourceDiagnosticParallelCommit.public result)))))).
Definition whole times gate jobs stride tStart tasks program:=
 Commit program(suffix times gate jobs stride tStart tasks).
Definition ReportTicks:=list(nat*SourceTypedRefProtocol.Event R.Report unit).
Definition CounterTicks:=list(nat*SourceTypedRefProtocol.Event(list nat)unit).
Inductive Event:=
 |External(events:IO.Trace)
 |ReportStored(replacement:R.Report)(events:ReportTicks)
 |WorkersStopped(resolveAll:bool)
 |CountersRead(value:list nat)(events:CounterTicks).
Fixpoint io(events:list Event):IO.Trace:=match events with
 |[]=>[]|External output::rest=>output++io rest|_::rest=>io rest end.
Lemma io_append first last:io(first++last)=io first++io last.
Proof. induction first as[|event rest IH];[reflexivity|destruct event;cbn[io app];rewrite IH;try reflexivity;apply app_assoc]. Qed.
Section Execution.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner stride total t0:nat).
Inductive Run:Program->C.State->C.ReportState->list Event->C.State->C.ReportState->
 list(nat*option SourcePromiseReportedProgram.V.P.Packet)->IO.Outcome C.Result->Prop:=
 |returned:forall s report value,Run(Return value)s report[]s report[](IO.Normal value)
 |committed:forall program next before report prefix mid calls result events after reportAfter tail out,
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
   program before prefix mid calls(IO.Normal result)->
  Run(next result)mid report events after reportAfter tail out->
  Run(Commit program next)before report(External prefix::events)after reportAfter(calls++tail)out
 |commit_failed:forall program next before report events after calls error,
  SourceParallelCommitCatchProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total t0
   program before events after calls(IO.Fault error)->
  Run(Commit program next)before report[External events]after report calls(IO.Fault error)
 |nanos:forall next before report value events after reportAfter calls out,
  Run(next value)before report events after reportAfter calls out->
  Run(Nanos next)before report(External[IO.Response IO.MonoNanos(inr value)]::events)after reportAfter calls out
 |millis:forall next before report value events after reportAfter calls out,
  Run(next value)before report events after reportAfter calls out->
  Run(Millis next)before report(External[IO.Response IO.MonoMs(inr value)]::events)after reportAfter calls out
 |registered:forall replacement next before report ticks written old events after reportAfter calls out,
  SourceTypedRefSwapCall.Call R.Report unit owner replacement report ticks written old->
  Run next before written events after reportAfter calls out->
  Run(Register replacement next)before report(ReportStored replacement ticks::events)after reportAfter calls out
 |stopped:forall resolve next before report mid events after reportAfter calls out,
  SourceParallelRuntimeStopControlCleanup.Run SourceParallelRuntimeMixedLive.Value ds hash base gate jobs resolve owner before mid->
  Run next mid report events after reportAfter calls out->
  Run(Stop resolve next)before report(WorkersStopped resolve::events)after reportAfter calls out
 |read_counters:forall next before report ticks mid counters events after reportAfter calls out,
  SourceTypedRefGetCall.Call(list nat)unit owner(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value before)
   ticks(SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value mid)counters->
  mid=SourceParallelRuntimeReferences.counters_changed SourceParallelRuntimeMixedLive.Value before
   (SourceParallelCallerMachine.counters SourceParallelRuntimeMixedLive.Value mid)->
  Run(next counters)mid report events after reportAfter calls out->
  Run(Counters next)before report(CountersRead counters ticks::events)after reportAfter calls out
 |output:forall program before report events out,IO.Runs program events out->
  Run(Output program)before report[External events]before report[]out.
End Execution.
Theorem clock_observations value:
 IO.Runs(IO.request IO.MonoNanos)[IO.Response IO.MonoNanos(inr value)](IO.Normal value) /\
 IO.Runs(IO.request IO.MonoMs)[IO.Response IO.MonoMs(inr value)](IO.Normal value).
Proof. split;constructor;[exact I|constructor|exact I|constructor]. Qed.
End SourceParallelPostCommitProgram.
