(** Recover literal command replies from the retained live-reference call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelRuntimeLiveControl SourceParallelCallerMachine
 SourceParallelRuntimeMachine SourceParallelRuntimeLiveProgress SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory.
Unset Implicit Arguments.
Module SourceParallelRuntimeLiveControlHistory.
Section Result.
Context(T:Type).
Theorem returned owner code before after value:
 SourceParallelRuntimeLiveControl.Call T owner code before after value -> exists events,
 SourceLiveCommandHistory.Runs T code events(SourceLiveCommands.Return value).
Proof.
 intros(previous & visits & Previous & Run & Frame & Returned).
 destruct(SourceLiveCommandHistory.history T _ _ _ Run owner)as[events History].
 unfold SourceParallelRuntimeMachine.entered in History;cbn[SourceParallelCallerMachine.live]in History.
 rewrite SourceLiveCommandHistory.local_same,Returned in History;cbn[SourceLiveCommandHistory.erase]in History.
 exists events;exact History.
Qed.
Theorem frame owner code before after value:
 SourceParallelRuntimeLiveControl.Call T owner code before after value ->
 after=SourceParallelRuntimeLiveProgress.attached T before(SourceParallelCallerMachine.live T after).
Proof. intros(previous & visits & Previous & Run & Frame & Returned);exact Frame. Qed.
Theorem value owner code before after value:
 SourceParallelRuntimeLiveControl.Call T owner code before after value ->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T after)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value).
Proof. intros(previous & visits & Previous & Run & Frame & Returned);exact Returned. Qed.
End Result.
End SourceParallelRuntimeLiveControlHistory.
Print Assumptions SourceParallelRuntimeLiveControlHistory.returned.
