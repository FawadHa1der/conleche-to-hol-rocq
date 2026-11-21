(** One concrete selected command preserves every simultaneous queue
    caller. The selected caller follows its source step; all others keep
    their private continuation and protected reference/acquisition phases. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorCommands SourceSchedulerQueueActorRebase
 SourceSchedulerQueueActorReferenceFrames SourceSchedulerQueueActorMutexFrames SourceSchedulerDeferredCallerPreservation
 SourceSchedulerDeferredCallerState SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCommandPreservation.
Section Payload.
Context(V:Type)(who:nat).
Theorem valid hash base gate ds jobs state out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who state)out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs state->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(SourceSchedulerQueueActorState.select V who state out).
Proof.
 intros Run Before.
 pose proof(SourceSchedulerDeferredCallerPreservation.preserved V who hash base gate ds jobs _ _(Before who)
 (SourceSchedulerQueueActorCommands.projection V who hash base gate ds jobs _ _ Run))as Selected.
 pose proof(SourceSchedulerQueueActorState.caller_shared_valid V who hash base gate ds jobs out Selected)as Shared.
 intro observer;destruct(Nat.eq_dec observer who)as[Same|Different].
 - subst observer;rewrite SourceSchedulerQueueActorState.selected;exact Selected.
 - rewrite(SourceSchedulerQueueActorState.other V who state out observer Different).
   eapply SourceSchedulerQueueActorRebase.valid;[exact Shared| | |exact(Before observer)].
   + pose proof(SourceSchedulerQueueActorReferenceFrames.other_phases V who hash base gate ds jobs _ _ observer Different Run)as Frame.
     rewrite SourceSchedulerQueueActorState.shared_caller in Frame;rewrite SourceSchedulerQueueActorState.shared_caller;exact Frame.
   + pose proof(SourceSchedulerQueueActorMutexFrames.other_acquiring V who hash base gate ds jobs _ _ observer Different Run)as Frame.
     rewrite SourceSchedulerQueueActorState.shared_caller in Frame;rewrite SourceSchedulerQueueActorState.shared_caller;exact Frame.
Qed.
Theorem physical hash base gate ds jobs state out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who state)out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs state->
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V state)(SourceSchedulerQueueActorState.shared V(SourceSchedulerQueueActorState.select V who state out)).
Proof.
 intros Run Before.
 pose proof(SourceSchedulerDeferredCallerPreservation.physical V who hash base gate ds jobs _ _(Before who)
 (SourceSchedulerQueueActorCommands.projection V who hash base gate ds jobs _ _ Run))as Actual.
 rewrite SourceSchedulerQueueActorState.shared_caller in Actual;exact Actual.
Qed.
Theorem both hash base gate ds jobs state out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who state)out->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs state->SourceSchedulerQueueActorState.Quiet V state->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(SourceSchedulerQueueActorState.select V who state out) /\
 SourceSchedulerQueueActorState.Quiet V(SourceSchedulerQueueActorState.select V who state out) /\
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V state)(SourceSchedulerQueueActorState.shared V(SourceSchedulerQueueActorState.select V who state out)).
Proof.
 intros Run Before Quiet;split;[eapply valid;[exact Run|exact Before]|split;[eapply SourceSchedulerQueueActorReferenceFrames.selected;[exact Run|exact Quiet]|eapply physical;[exact Run|exact Before]]].
Qed.
End Payload.
End SourceSchedulerQueueActorCommandPreservation.
Print Assumptions SourceSchedulerQueueActorCommandPreservation.both.
