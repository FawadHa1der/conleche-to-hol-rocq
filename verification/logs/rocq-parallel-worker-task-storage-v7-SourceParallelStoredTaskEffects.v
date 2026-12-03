(** Source-only draft: report/drain observations read concrete immutable
    task cells. Worker progress may occur between observations. Wait has
    no constructor for an unfinished/missing task; finite execution needs
    an actual stored reply, and no termination/fairness premise is hidden.
    A task Except error is returned as data. Native asTask/getTaskState/
    wait and error-producing worker steps remain separate refinements. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelWorkerTaskStore.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelTaskReport.
From ConLeche Require Import SourceParallelTaskReportFacts.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceTypedRefGetCall.
From ConLeche Require Import SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelStoredTaskEffects.
Module T:=SourceParallelWorkerTaskStore.
Module E:=SourceParallelTaskEffects.
Definition withSelf(s:T.State)(reference:SourceTypedRefProtocol.State SourceStats.WStats unit):T.State:=
 T.state(SourceParallelCallerMachine.state T.Value
 (SourceParallelCallerMachine.caller T.Value(T.runtime s))
 (SourceParallelCallerMachine.live T.Value(T.runtime s))
 (SourceParallelCallerMachine.stop T.Value(T.runtime s))reference
 (SourceParallelCallerMachine.counters T.Value(T.runtime s)))(T.tasks s).
Definition StoredEvent(s:T.State)(event:E.Event):Prop:=match event with
 |E.Waited handle reply=>exists origin,T.tasks s handle=Some(T.Completed origin reply)
 |_=>True end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(origins:list SourceParallelInstallTaskOrigins.Origin)(reader:nat).
Inductive Runs{A}:E.Program A->T.State->list E.Event->T.State->A->Prop:=
 |done:forall s value,Runs(E.Return value)s[]s value
 |progress:forall program before event middle trace after value,
 T.Step mode fuel pins ds hash parts base gate jobs sharedId origins before event middle->
 Runs program middle trace after value->Runs program before trace after value
 |finished_running:forall s handle next origin owner pc trace after value,
 T.tasks s handle=Some(T.Working origin owner pc)->
 Runs(next false)s trace after value->
 Runs(E.HasFinished handle next)s(E.Finished handle false::trace)after value
 |finished_stored:forall s handle next origin reply trace after value,
 T.tasks s handle=Some(T.Completed origin reply)->
 Runs(next true)s trace after value->
 Runs(E.HasFinished handle next)s(E.Finished handle true::trace)after value
 |wait_stored:forall s handle next origin reply trace after value,
 T.tasks s handle=Some(T.Completed origin reply)->
 Runs(next reply)s trace after value->
 Runs(E.Wait handle next)s(E.Waited handle reply::trace)after value
 |self_read:forall s next ticks reference own trace after value,
 SourceTypedRefGetCall.Call SourceStats.WStats unit reader
 (SourceParallelCallerMachine.self T.Value(T.runtime s))ticks reference own->
 Runs(next own)(withSelf s reference)trace after value->
 Runs(E.GetSelf next)s(E.SelfRead own::trace)after value.
Theorem erase A(program:E.Program A)before events after value:
 Runs program before events after value->E.Runs program events value.
Proof.
 intro Actual;induction Actual.
 - constructor.
 - exact IHActual.
 - apply E.finished;exact IHActual.
 - apply E.finished;exact IHActual.
 - apply E.waited;exact IHActual.
 - apply E.self;exact IHActual.
Qed.
Theorem completed A(program:E.Program A)before events after value handle origin reply:
 Runs program before events after value->T.tasks before handle=Some(T.Completed origin reply)->
 T.tasks after handle=Some(T.Completed origin reply).
Proof.
 intro Actual;induction Actual;intro Stored.
 - exact Stored.
 - apply IHActual;eapply T.completed_step;[exact H|exact Stored].
 - apply IHActual;exact Stored.
 - apply IHActual;exact Stored.
 - apply IHActual;exact Stored.
 - apply IHActual;exact Stored.
Qed.
Theorem observed_storage A(program:E.Program A)before events after value:
 Runs program before events after value->Forall(StoredEvent after)events.
Proof.
 intro Actual;induction Actual.
 - constructor.
 - exact IHActual.
 - constructor;[exact I|exact IHActual].
 - constructor;[exact I|exact IHActual].
 - constructor;[exists origin;eapply completed;[exact Actual|exact H]|exact IHActual].
 - constructor;[exact I|exact IHActual].
Qed.
Theorem stable_wait A handle(next:E.Reply->E.Program A)before events after value origin reply:
 T.tasks before handle=Some(T.Completed origin reply)->
 Runs(E.Wait handle next)before events after value->exists rest,
 events=E.Waited handle reply::rest /\ E.Runs(next reply)rest value.
Proof.
 intros Stored Actual.
 pose proof(completed _ _ _ _ _ _ _ _ _ Actual Stored)as Final.
 pose proof(observed_storage _ _ _ _ _ _ Actual)as All.
 destruct(E.wait_inv _ _ _ _ _(erase _ _ _ _ _ _ Actual))as[answer[rest[Events Tail]]].
 rewrite Events in All;inversion All as[|head tail Here Remaining];subst.
 destruct Here as[birth At].
 assert(Same:answer=reply)by congruence;subst answer.
 exists rest;split;[reflexivity|exact Tail].
Qed.
Theorem drain_stored handles before events after value:
 Runs(SourceParallelTaskReport.drain handles)before events after value->exists replies,
 map fst replies=handles /\ events=map(fun pair=>E.Waited(fst pair)(snd pair))replies /\
 value=tt /\ Forall(fun pair=>exists origin,
 T.tasks after(fst pair)=Some(T.Completed origin(snd pair)))replies.
Proof.
 intro Actual.
 destruct(SourceParallelTaskReportFacts.drain_exact handles events value(erase _ _ _ _ _ _ Actual))as[replies[Handles[Events Value]]].
 exists replies;split;[exact Handles|split;[exact Events|split;[exact Value|]]].
 pose proof(observed_storage _ _ _ _ _ _ Actual)as All;rewrite Events in All.
 rewrite Forall_forall in All|-*;intros[handle reply]Member.
 apply(All(E.Waited handle reply));apply in_map_iff;exists(handle,reply);split;[reflexivity|exact Member].
Qed.
Theorem report_stored jobsCount tStart tEnd handles before events after value:
 Runs(SourceParallelTaskReport.report jobsCount tStart tEnd handles)before events after value->
 exists observed own,
 map fst observed=handles /\
 events=SourceParallelTaskReport.events observed++[E.SelfRead own] /\
 value=Some(SourceStats.mkPoolRep(SourceParallelTaskReport.name(SourceParallelTaskReport.pending observed))
 jobsCount(Some(SourceStats.text("the commit thread"%string)))tStart tEnd
 (SourceParallelTaskReport.workers observed++[own])) /\
 Forall(StoredEvent after)events.
Proof.
 intro Actual.
 destruct(SourceParallelTaskReportFacts.report_exact jobsCount tStart tEnd handles events value
 (erase _ _ _ _ _ _ Actual))as[observed[own[Handles[Events Value]]]].
 exists observed,own;split;[exact Handles|split;[exact Events|split;[exact Value|]]].
 exact(observed_storage _ _ _ _ _ _ Actual).
Qed.
End Program.
End SourceParallelStoredTaskEffects.
