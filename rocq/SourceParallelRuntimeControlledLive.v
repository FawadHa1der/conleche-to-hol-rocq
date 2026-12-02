(** Literal guarded live-reference calls used by installTimed. The
    enabled branch retains its actual reference trace; the disabled branch
    leaves the runtime unchanged. Neither branch accepts a runtime receipt. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeLiveControl SourceParallelRuntimeLiveControlHistory
 SourceParallelRuntimeLiveProgress SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceLiveMachine SourceLiveCommands SourceLiveCommandBind
 SourceLiveProgramBounds SourceLiveReferenceWrites.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledLive.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Definition Guarded(active:bool)program before after:=if active then
 SourceParallelRuntimeLiveControl.Call SourceParallelRuntimeMixedLive.Value owner
  (SourceParallelRuntimeMixedLive.embed unit program(fun _=>SourceParallelRuntimeMixedLive.Done))before after SourceParallelRuntimeMixedLive.Done
 else after=before.
Theorem actual active program before after:Guarded active program before after->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 unfold Guarded;destruct active.
 - intro Call;exact(SourceParallelRuntimeLiveControl.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner _ _ _ _ Call).
 - intro Same;subst after;eexists;constructor.
Qed.
Theorem frame active program before after:Guarded active program before after->
 after=SourceParallelRuntimeLiveProgress.attached SourceParallelRuntimeMixedLive.Value before
  (SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after).
Proof.
 unfold Guarded;destruct active.
 - intro Call;exact(SourceParallelRuntimeLiveControlHistory.frame SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Call).
 - intro Same;subst after;symmetry;apply SourceParallelRuntimeLiveProgress.attached_same.
Qed.
Theorem caller active program before after:Guarded active program before after->
 SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value after=SourceParallelCallerMachine.caller SourceParallelRuntimeMixedLive.Value before.
Proof. intro Call;rewrite(frame active program before after Call);reflexivity. Qed.
Theorem complete active program stride programs prefix before previous:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded unit(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))program->
 exists after,Guarded active program before after /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=
 SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if active then SourceParallelRuntimeMixedLive.Done else previous)).
Proof.
 intros Prefix Previous Bound;destruct active;[|exists before;split;[reflexivity|exact Previous]].
 assert(Embedded:SourceLiveProgramBounds.Bounded SourceParallelRuntimeMixedLive.Value
  (length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))
  (length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))
  (SourceParallelRuntimeMixedLive.embed unit program(fun _=>SourceParallelRuntimeMixedLive.Done))).
 { unfold SourceParallelRuntimeMixedLive.embed;apply SourceLiveProgramBounds.bind;[exact Bound|intro value;exact I]. }
 destruct(SourceParallelRuntimeLiveControl.initialized SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner stride programs prefix before _ previous Prefix Previous Embedded)as(after & value & Call).
 destruct(SourceParallelRuntimeLiveControlHistory.returned SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Call)as[events History].
 destruct(SourceLiveCommandBind.mapped unit SourceParallelRuntimeMixedLive.Value program(fun _=>SourceParallelRuntimeMixedLive.Done)events value History)as[unitValue[Source Equal]];subst value.
 exists after;split;[exact Call|exact(SourceParallelRuntimeLiveControlHistory.value SourceParallelRuntimeMixedLive.Value owner _ _ _ _ Call)].
Qed.
End Program.
End SourceParallelRuntimeControlledLive.
Print Assumptions SourceParallelRuntimeControlledLive.actual.
Print Assumptions SourceParallelRuntimeControlledLive.complete.
