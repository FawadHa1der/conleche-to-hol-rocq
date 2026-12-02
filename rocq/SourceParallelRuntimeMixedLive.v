(** One live runtime result type accommodates worker Unit calls and
    reporter text calls together. Embedding a result adds no live instructions;
    source command histories and replies are recovered from actual execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeFramedLive SourceLiveProgramBounds
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory SourceLiveCommandBind
 SourceLiveCommandReport SourceLiveReferenceWrites SourcePoolLive.
Unset Implicit Arguments.
Module SourceParallelRuntimeMixedLive.
Inductive Value:=Done|Text(value:list nat).
Definition embed A(program:SourceLiveCommands.Program A)(tag:A->Value):=
 SourceLiveCommands.bind A Value program(fun value=>SourceLiveCommands.Return(tag value)).
Definition begin worker key time:=embed unit(SourceLiveCommands.begin worker key time)(fun _=>Done).
Definition idle worker:=embed unit(SourceLiveCommands.idle worker)(fun _=>Done).
Definition report now count label:=embed(list nat)(SourceLiveCommands.report now count label)Text.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem mapped A program tag stride programs visits before previous:
 SourceParallelRuntimeMachine.Trace Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors Value(SourceParallelCallerMachine.live Value before)owner=SourceLiveMachine.Running Value(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded A(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))program->
 exists calls after value events,
 SourceParallelRuntimeLiveCall.Call Value mode fuel pins ds hash parts base gate jobs owner(embed A program tag)before calls after(tag value) /\
 SourceLiveCommandHistory.Runs A program events(SourceLiveCommands.Return value) /\ SourceParallelRuntimeFramedLive.Frame Value owner before after.
Proof.
 intros Run Previous Bound.
 assert(Embedded:SourceLiveProgramBounds.Bounded Value(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))(embed A program tag)).
 { unfold embed;apply SourceLiveProgramBounds.bind;[exact Bound|intro value;exact I]. }
 destruct(SourceParallelRuntimeFramedLive.initialized Value mode fuel pins ds hash parts base gate jobs owner stride programs visits before(embed A program tag)previous Run Previous Embedded)as(calls & after & result & Call & Frame).
 destruct(SourceParallelRuntimeLiveCall.returned Value mode fuel pins ds hash parts base gate jobs owner _ _ _ _ _ Call)as[events History].
 destruct(SourceLiveCommandBind.mapped A Value program tag events result History)as[value[Source Equal]];subst result.
 exists calls,after,value,events;split;[exact Call|split;assumption].
Qed.
Theorem begin_complete stride programs visits before previous worker key time:
 SourceParallelRuntimeMachine.Trace Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors Value(SourceParallelCallerMachine.live Value before)owner=SourceLiveMachine.Running Value(SourceLiveCommands.Return previous)->
 exists calls after,SourceParallelRuntimeLiveCall.Call Value mode fuel pins ds hash parts base gate jobs owner(begin worker key time)before calls after Done /\ SourceParallelRuntimeFramedLive.Frame Value owner before after.
Proof.
 intros Run Previous.
 destruct(mapped unit(SourceLiveCommands.begin worker key time)(fun _=>Done)stride programs visits before previous Run Previous(SourceLiveProgramBounds.begin _ _ worker key time))as(calls & after & value & events & Call & Source & Frame).
 exists calls,after;split;assumption.
Qed.
Theorem idle_complete stride programs visits before previous worker:
 SourceParallelRuntimeMachine.Trace Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors Value(SourceParallelCallerMachine.live Value before)owner=SourceLiveMachine.Running Value(SourceLiveCommands.Return previous)->
 exists calls after,SourceParallelRuntimeLiveCall.Call Value mode fuel pins ds hash parts base gate jobs owner(idle worker)before calls after Done /\ SourceParallelRuntimeFramedLive.Frame Value owner before after.
Proof.
 intros Run Previous.
 destruct(mapped unit(SourceLiveCommands.idle worker)(fun _=>Done)stride programs visits before previous Run Previous(SourceLiveProgramBounds.idle _ _ worker))as(calls & after & value & events & Call & Source & Frame).
 exists calls,after;split;assumption.
Qed.
Theorem report_complete stride programs visits before previous now label:
 SourceParallelRuntimeMachine.Trace Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors Value(SourceParallelCallerMachine.live Value before)owner=SourceLiveMachine.Running Value(SourceLiveCommands.Return previous)->
 exists calls after text events summary,
 SourceParallelRuntimeLiveCall.Call Value mode fuel pins ds hash parts base gate jobs owner(report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))label)before calls after(Text text) /\
 SourceParallelRuntimeMachine.Trace Value mode fuel pins ds hash parts base gate jobs before(before::calls)after /\
 SourceLiveCommandReport.Reads now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))0 SourcePoolLive.empty events summary /\
 text=SourcePoolLive.render now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))label summary /\ SourceParallelRuntimeFramedLive.Frame Value owner before after.
Proof.
 intros Run Previous.
 destruct(mapped(list nat)(SourceLiveCommands.report now(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live Value(SourceParallelCallerMachine.live Value before))))label)Text stride programs visits before previous Run Previous(SourceLiveProgramBounds.report _ _ now label))
 as(calls & after & text & events & Call & Source & Frame).
 destruct(SourceLiveCommandReport.report now _ label events text Source)as[summary[Reads Render]].
 exists calls,after,text,events,summary;split;[exact Call|split;[eapply SourceParallelRuntimeLiveCall.executed;exact Call|split;[exact Reads|split;assumption]]].
Qed.
End Program.
End SourceParallelRuntimeMixedLive.
Print Assumptions SourceParallelRuntimeMixedLive.report_complete.
