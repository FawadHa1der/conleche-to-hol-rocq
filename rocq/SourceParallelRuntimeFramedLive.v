(** Construct complete live calls while retaining the actual caller,
    stop flag, private statistics and commit counters. These equalities
    follow from the constructed reference-only execution, not from an
    assumption that an arbitrary runtime trace preserves those fields. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeLiveProgress SourceParallelRuntimeCoherence SourceLiveProgramFrames
 SourceLiveProgramBounds SourceLivePendingCoherence SourceLiveReferenceInitial SourceLiveReferenceWrites
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeFramedLive.
Section Result.
Context(T:Type).
Definition Frame owner(before after:SourceParallelCallerMachine.State T):=
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before /\
 (forall other,other<>owner->SourceLiveMachine.actors T(SourceParallelCallerMachine.live T after)other=SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)other).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Theorem complete before values code previous:
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T before)->SourceLiveReferenceWrites.Model values(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists visits after value,SourceParallelRuntimeLiveCall.Call T mode fuel pins ds hash parts base gate jobs owner code before visits after value /\ Frame owner before after.
Proof.
 intros Coherent Model Previous Bound;set(entered:=SourceParallelRuntimeMachine.entered T before owner code).
 assert(Prepared:SourceLiveProgramFrames.Prepared T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(SourceParallelCallerMachine.live T entered)).
 { split;[eapply SourceLivePendingCoherence.enter;[exact Coherent|exact Previous]|split;[exists values;exact Model|split;reflexivity]]. }
 assert(Control:SourceLiveMachine.actors T(SourceParallelCallerMachine.live T entered)owner=SourceLiveMachine.Running T code).
 { unfold entered,SourceParallelRuntimeMachine.entered;cbn[SourceParallelCallerMachine.live];apply SourceLiveCommandHistory.local_same. }
 destruct(SourceLiveProgramFrames.complete T owner _ _ code Bound(SourceParallelCallerMachine.live T entered)Prepared Control)as(visits & liveAfter & value & Run & Returned & Others).
 destruct(SourceParallelRuntimeLiveProgress.lift T mode fuel pins ds hash parts base gate jobs owner _ _ _ Run entered)as[actual Actual];rewrite SourceParallelRuntimeLiveProgress.attached_same in Actual.
 exists actual,(SourceParallelRuntimeLiveProgress.attached T entered liveAfter),value;split.
 - exists previous;split;[exact Previous|split;[exact Actual|exact Returned]].
 - split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
   intros other Different;cbn[SourceParallelRuntimeLiveProgress.attached SourceParallelCallerMachine.live];rewrite Others by exact Different.
   unfold entered,SourceParallelRuntimeMachine.entered;cbn[SourceParallelCallerMachine.live];apply SourceLiveCommandHistory.local_other;exact Different.
Qed.
Theorem initialized stride programs visits before code previous:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits before->
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded T(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))))code->
 exists calls after value,SourceParallelRuntimeLiveCall.Call T mode fuel pins ds hash parts base gate jobs owner code before calls after value /\ Frame owner before after.
Proof.
 intros Run Previous Bound.
 assert(Initial:SourceLiveReferenceWrites.Model(SourcePoolLive.SourcePoolLive.initial(SourcePromiseFineCommitInitial.SourcePromiseFineCommitInitial.liveSize stride jobs))
  (SourceLiveMachine.live T(SourceParallelCallerMachine.live T(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs))))by(apply SourceLiveReferenceInitial.initialized).
 destruct(SourceParallelRuntimeMachine.live_model T mode fuel pins ds hash parts base gate jobs _ _ _ Run _ Initial)as[values Model].
 eapply complete;[eapply SourceParallelRuntimeCoherence.initialized;exact Run|exact Model|exact Previous|exact Bound].
Qed.
End Program.
End Result.
End SourceParallelRuntimeFramedLive.
Print Assumptions SourceParallelRuntimeFramedLive.initialized.
