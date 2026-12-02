(** Finite prefixes of literal nextReady control, including actual waits,
    notifications, reacquisition and recursive retries. Each instruction
    retains its concrete call; the common runtime trace is derived. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeNextReadyCursor SourceParallelReadNextReadyCursor SourceParallelReadIdleControl
 SourceParallelReadCalls SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadNextReadyProgram.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step(owner:nat):SourceSchedulerNextReadyControl.State->SourceParallelCallerMachine.State T->
 list SourceSchedulerNextReadyControl.Event->SourceSchedulerNextReadyControl.State->SourceParallelCallerMachine.State T->Prop:=
 |cursor:forall low high before after events next,
 SourceParallelRuntimeNextReadyCursor.Executed T ds hash base gate jobs owner low high before after events next->
 Step owner(SourceSchedulerNextReadyControl.mkState low high SourceSchedulerNextReadyControl.Stop)before events next after
 |idle:forall control before event next after,
 SourceParallelReadIdleControl.Step T ds hash base gate jobs owner control before event next after->
 Step owner control before[event]next after.
Inductive Runs(owner:nat):SourceSchedulerNextReadyControl.State->SourceParallelCallerMachine.State T->
 list SourceSchedulerNextReadyControl.Event->SourceSchedulerNextReadyControl.State->SourceParallelCallerMachine.State T->Prop:=
 |done:forall control machine,Runs owner control machine[]control machine
 |more:forall control before first middle next last final after,
 Step owner control before first middle next->Runs owner middle next last final after->
 Runs owner control before(first++last)final after.
Theorem runtime_step owner control before events next after:
 Step owner control before events next after->exists visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;destruct Run.
 - destruct(SourceParallelRuntimeNextReadyCursor.actual T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ H)as[visits Actual].
   exists visits;apply SourceParallelRuntimeReadMachine.included;exact Actual.
 - exact(SourceParallelReadIdleControl.runtime_step T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ H).
Qed.
Theorem source_step stride programs prefix owner control before events next after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 Step owner control before events next after->
 SourceSchedulerNextReadyTrace.Runs(length ds)control events next.
Proof.
 intros Prefix Run;destruct Run.
 - exact(SourceParallelReadNextReadyCursor.control T mode fuel pins ds hash parts base gate jobs stride programs prefix _ _ _ _ _ _ _ Prefix H).
 - eapply SourceSchedulerNextReadyTrace.more;[exact(SourceParallelReadIdleControl.control_step T ds hash base gate jobs _ _ _ _ _ _ H)|constructor].
Qed.
Theorem runtime owner control before events next after:
 Runs owner control before events next after->exists visits,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run.
 - exists[machine];constructor.
 - destruct(runtime_step _ _ _ _ _ _ H)as[firstVisits First];destruct IHRun as[lastVisits Last].
   eapply SourceParallelReadCalls.append;[exact First|exact Last].
Qed.
Theorem control owner control before events next after:
 Runs owner control before events next after->forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerNextReadyTrace.Runs(length ds)control events next.
Proof.
 intro Run;induction Run;intros stride programs prefix Prefix;[constructor|].
 destruct(runtime_step _ _ _ _ _ _ H)as[visits Actual].
 destruct(SourceParallelReadCalls.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)as[joined Initialized].
 eapply SourceSchedulerNextReadyTrace.append.
 - exact(source_step stride programs prefix _ _ _ _ _ _ Prefix H).
 - exact(IHRun stride programs joined Initialized).
Qed.
End Program.
End SourceParallelReadNextReadyProgram.
Print Assumptions SourceParallelReadNextReadyProgram.runtime.
Print Assumptions SourceParallelReadNextReadyProgram.control.
