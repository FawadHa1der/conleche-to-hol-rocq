(** The literal live begin, idle and report programs now have constructed
    calls from an initialized common runtime. Reporting returns text derived
    from its actual separate read replies, including intervening holder ticks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeLiveProgress SourceLiveProgramBounds
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory SourceLiveCommandReport
 SourceLiveReferenceWrites SourcePoolLive.
Unset Implicit Arguments.
Module SourceParallelRuntimeLiteralLive.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem begin_complete stride programs visits before previous worker key time:
 SourceParallelRuntimeMachine.Trace unit mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial unit ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors unit(SourceParallelCallerMachine.live unit before)owner=SourceLiveMachine.Running unit(SourceLiveCommands.Return previous)->
 exists calls after value,SourceParallelRuntimeLiveCall.Call unit mode fuel pins ds hash parts base gate jobs owner(SourceLiveCommands.begin worker key time)before calls after value.
Proof.
 intros Run Previous;eapply SourceParallelRuntimeLiveProgress.initialized;[exact Run|exact Previous|apply SourceLiveProgramBounds.begin].
Qed.
Theorem idle_complete stride programs visits before previous worker:
 SourceParallelRuntimeMachine.Trace unit mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial unit ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors unit(SourceParallelCallerMachine.live unit before)owner=SourceLiveMachine.Running unit(SourceLiveCommands.Return previous)->
 exists calls after value,SourceParallelRuntimeLiveCall.Call unit mode fuel pins ds hash parts base gate jobs owner(SourceLiveCommands.idle worker)before calls after value.
Proof.
 intros Run Previous;eapply SourceParallelRuntimeLiveProgress.initialized;[exact Run|exact Previous|apply SourceLiveProgramBounds.idle].
Qed.
Theorem report_complete stride programs visits before previous now label:
 SourceParallelRuntimeMachine.Trace(list nat)mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial(list nat)ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors(list nat)(SourceParallelCallerMachine.live(list nat)before)owner=SourceLiveMachine.Running(list nat)(SourceLiveCommands.Return previous)->
 exists calls after text events summary,
 SourceParallelRuntimeLiveCall.Call(list nat)mode fuel pins ds hash parts base gate jobs owner
  (SourceLiveCommands.report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)(SourceParallelCallerMachine.live(list nat)before))))label)before calls after text /\
 SourceParallelRuntimeMachine.Trace(list nat)mode fuel pins ds hash parts base gate jobs before(before::calls)after /\
 SourceLiveCommandHistory.Runs(list nat)
  (SourceLiveCommands.report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)(SourceParallelCallerMachine.live(list nat)before))))label)events(SourceLiveCommands.Return text) /\
 SourceLiveCommandReport.Reads now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)(SourceParallelCallerMachine.live(list nat)before))))0 SourcePoolLive.empty events summary /\
 text=SourcePoolLive.render now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)(SourceParallelCallerMachine.live(list nat)before))))label summary.
Proof.
 intros Run Previous.
 destruct(SourceParallelRuntimeLiveProgress.initialized(list nat)mode fuel pins ds hash parts base gate jobs owner stride programs visits before
  (SourceLiveCommands.report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live(list nat)(SourceParallelCallerMachine.live(list nat)before))))label)previous Run Previous
  (SourceLiveProgramBounds.report _ _ now label))as(calls & after & text & Call).
 destruct(SourceParallelRuntimeLiveCall.returned(list nat)mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ Call)as[events History].
 destruct(SourceLiveCommandReport.report now _ label events text History)as[summary[Reads Render]].
 exists calls,after,text,events,summary;split;[exact Call|split;[eapply SourceParallelRuntimeLiveCall.executed;exact Call|split;[exact History|split;assumption]]].
Qed.
End Program.
End SourceParallelRuntimeLiteralLive.
Print Assumptions SourceParallelRuntimeLiteralLive.report_complete.
