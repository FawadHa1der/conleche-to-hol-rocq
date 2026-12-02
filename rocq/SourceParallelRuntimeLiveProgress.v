(** Construct a complete dynamically entered live call in the common
    runtime. Its protocol model and pending-control invariant are derived
    from the same initialized execution; command answers come from actual
    reference ticks. Enclosing task PCs still select each call program. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeCoherence SourceLiveProgramProgress
 SourceLiveProgramBounds SourceLivePendingCoherence SourceLiveReferenceInitial SourceLiveReferenceWrites
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeLiveProgress.
Section Result.
Context(T:Type).
Definition attached(anchor:SourceParallelCallerMachine.State T)live:=SourceParallelCallerMachine.state T(SourceParallelCallerMachine.caller T anchor)live(SourceParallelCallerMachine.stop T anchor)(SourceParallelCallerMachine.self T anchor)(SourceParallelCallerMachine.counters T anchor).
Lemma attached_same anchor:attached anchor(SourceParallelCallerMachine.live T anchor)=anchor.
Proof. destruct anchor;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem lift before visits after:SourceLiveMachine.Trace T before visits after->forall anchor,
 exists actual,SourceParallelRuntimeLiveCall.Runs T mode fuel pins ds hash parts base gate jobs owner(attached anchor before)actual(attached anchor after).
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH];intro anchor.
 - exists[attached anchor s];constructor.
 - destruct(IH anchor)as[actual Tail];exists(attached anchor s::actual);eapply SourceParallelRuntimeLiveCall.more;[apply SourceParallelRuntimeLiveCall.primitive;apply SourceParallelCallerMachine.progress;exact Step|exact Tail].
Qed.
Theorem complete before values code previous:
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T before)->SourceLiveReferenceWrites.Model values(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists visits after value,SourceParallelRuntimeLiveCall.Call T mode fuel pins ds hash parts base gate jobs owner code before visits after value.
Proof.
 intros Coherent Model Previous Bound;set(entered:=SourceParallelRuntimeMachine.entered T before owner code).
 assert(Prepared:SourceLiveProgramProgress.Prepared T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(SourceParallelCallerMachine.live T entered)).
 { split;[eapply SourceLivePendingCoherence.enter;[exact Coherent|exact Previous]|split;[exists values;exact Model|split;reflexivity]]. }
 assert(Control:SourceLiveMachine.actors T(SourceParallelCallerMachine.live T entered)owner=SourceLiveMachine.Running T code).
 { unfold entered,SourceParallelRuntimeMachine.entered;cbn[SourceParallelCallerMachine.live];apply SourceLiveCommandHistory.local_same. }
 destruct(SourceLiveProgramProgress.complete T owner _ _ code Bound(SourceParallelCallerMachine.live T entered)Prepared Control)as(visits & liveAfter & value & Run & Returned).
 destruct(lift _ _ _ Run entered)as[actual Actual];rewrite attached_same in Actual.
 exists actual,(attached entered liveAfter),value;exists previous;split;[exact Previous|split;[exact Actual|exact Returned]].
Qed.
Theorem initialized stride programs visits before code previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists calls after value,SourceParallelRuntimeLiveCall.Call T mode fuel pins ds hash parts base gate jobs owner code before calls after value.
Proof.
 intros Run Previous Bound.
 assert(Initial:SourceLiveReferenceWrites.Model(SourcePoolLive.SourcePoolLive.initial(SourcePromiseFineCommitInitial.SourcePromiseFineCommitInitial.liveSize stride jobs))
  (SourceLiveMachine.live T(SourceParallelCallerMachine.live T(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs))))by(apply SourceLiveReferenceInitial.initialized).
 destruct(SourceParallelRuntimeMachine.live_model T mode fuel pins ds hash parts base gate jobs _ _ _ Run _ Initial)as[values Model].
 eapply complete;[eapply SourceParallelRuntimeCoherence.initialized;exact Run|exact Model|exact Previous|exact Bound].
Qed.
End Program.
End Result.
End SourceParallelRuntimeLiveProgress.
Print Assumptions SourceParallelRuntimeLiveProgress.initialized.
