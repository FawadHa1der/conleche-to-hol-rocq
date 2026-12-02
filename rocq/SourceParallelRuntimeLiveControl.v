(** Literal live calls retain their reference instructions and exact
    runtime attachment. Caller preservation is derived from that control,
    so timing code need not assume a generic runtime trace has a frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeLiveProgress SourceParallelRuntimeCoherence SourceLiveProgramFrames
 SourceLiveProgramBounds SourceLivePendingCoherence SourceLiveReferenceInitial SourceLiveReferenceWrites
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeLiveControl.
Section Result.
Context(T:Type).
Definition Call owner code before after value:=exists previous visits,
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous) /\
 SourceLiveMachine.Trace T
  (SourceParallelCallerMachine.live T(SourceParallelRuntimeMachine.entered T before owner code))visits
  (SourceParallelCallerMachine.live T after) /\
 after=SourceParallelRuntimeLiveProgress.attached T before(SourceParallelCallerMachine.live T after) /\
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T after)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value).
Theorem caller owner code before after value:Call owner code before after value->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros(previous & visits & Previous & Run & Frame & Returned);rewrite Frame;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem actual code before after value:Call owner code before after value->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros(previous & visits & Previous & Run & Frame & Returned).
 destruct(SourceParallelRuntimeLiveProgress.lift T mode fuel pins ds hash parts base gate jobs owner _ _ _ Run before)as[actual Actual].
 assert(Start:SourceParallelRuntimeLiveProgress.attached T before
  (SourceParallelCallerMachine.live T(SourceParallelRuntimeMachine.entered T before owner code))=
  SourceParallelRuntimeMachine.entered T before owner code)by(reflexivity).
 rewrite Start,<-Frame in Actual.
 exists(before::actual);eapply SourceParallelRuntimeMachine.more;[eapply SourceParallelRuntimeMachine.live_call;exact Previous|].
 exact(SourceParallelRuntimeLiveCall.actual T mode fuel pins ds hash parts base gate jobs owner _ _ _ Actual).
Qed.
Theorem complete before values code previous:
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T before)->SourceLiveReferenceWrites.Model values(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists after value,Call owner code before after value.
Proof.
 intros Coherent Model Previous Bound;set(entered:=SourceParallelRuntimeMachine.entered T before owner code).
 assert(Prepared:SourceLiveProgramFrames.Prepared T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(SourceParallelCallerMachine.live T entered)).
 { split;[eapply SourceLivePendingCoherence.enter;[exact Coherent|exact Previous]|split;[exists values;exact Model|split;reflexivity]]. }
 assert(Control:SourceLiveMachine.actors T(SourceParallelCallerMachine.live T entered)owner=SourceLiveMachine.Running T code).
 { unfold entered,SourceParallelRuntimeMachine.entered;cbn[SourceParallelCallerMachine.live];apply SourceLiveCommandHistory.local_same. }
 destruct(SourceLiveProgramFrames.complete T owner _ _ code Bound(SourceParallelCallerMachine.live T entered)Prepared Control)as(visits & liveAfter & value & Run & Returned & Others).
 exists(SourceParallelRuntimeLiveProgress.attached T before liveAfter),value.
 exists previous,visits;split;[exact Previous|split;[exact Run|split;[reflexivity|exact Returned]]].
Qed.
Theorem initialized stride programs visits before code previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists after value,Call owner code before after value.
Proof.
 intros Run Previous Bound.
 assert(Initial:SourceLiveReferenceWrites.Model(SourcePoolLive.SourcePoolLive.initial(SourcePromiseFineCommitInitial.SourcePromiseFineCommitInitial.liveSize stride jobs))
  (SourceLiveMachine.live T(SourceParallelCallerMachine.live T(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs))))by(apply SourceLiveReferenceInitial.initialized).
 destruct(SourceParallelRuntimeMachine.live_model T mode fuel pins ds hash parts base gate jobs _ _ _ Run _ Initial)as[values Model].
 eapply complete;[eapply SourceParallelRuntimeCoherence.initialized;exact Run|exact Model|exact Previous|exact Bound].
Qed.
End Program.
End Result.
End SourceParallelRuntimeLiveControl.
Print Assumptions SourceParallelRuntimeLiveControl.initialized.

Print Assumptions SourceParallelRuntimeLiveControl.actual.
