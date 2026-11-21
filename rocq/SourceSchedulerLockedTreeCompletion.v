(** After the actual lock acquisition, source tree instructions complete
    through physical reference steps. Entry ownership, callback selection,
    invocation availability and the pop value are all derived. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredEntryCalls SourceSchedulerTreeInstructionComplete
 SourceSchedulerDeferredLockedEntry SourceSchedulerDeferredActions SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredExecution SourceSchedulerRoutedState SourceSchedulerRoutedQueue
 SourceDeferredTreeModifyOnly SourceDeferredConcurrentRefs SourceDeferredTransactionView SourceDeferredRefCalls
 SourceSchedulerMutex SourceSchedulerDeferredLock SourceTypedRefHistory SourceSchedulerTreeModifyCaller
 SourceSchedulerDeferredCallerExecution SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerLockedTreeCompletion.
Section Payload.
Context(V:Type)(who:nat).
Theorem insert hash base gate ds jobs s kept records next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Only Idle Own Layout.
 destruct(SourceSchedulerRawDeferredEntry.enqueued V hash base gate ds jobs s who kept records Valid Idle Own Layout)as[setup[Entry SetupValid]].
 destruct(SourceSchedulerDeferredEntryCalls.enqueue_view V who s kept records setup Entry)as[Same Permit].
 assert(SetupOnly:SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V setup)).
 { unfold SourceDeferredTreeModifyOnly.Only;rewrite Same;exact Only. }
 destruct(SourceSchedulerDeferredEntryCalls.available V who hash base gate ds jobs s(SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))Valid Only Idle)as[raw Call].
 rewrite<-Same in Call.
 destruct(SourceSchedulerTreeInstructionComplete.insert V who hash base gate ds jobs setup records next raw SetupValid SetupOnly Permit Call)as[out[After Run]].
 exists out;split;[exact After|eapply SourceSchedulerDeferredCallerExecution.more;[eapply SourceSchedulerDeferredCallerSteps.enqueue_setup;[exact Idle|exact Own|exact Layout|exact Entry]|exact Run]].
Qed.
Lemma pop_selected s setup:SourceSchedulerRawDeferredEntry.pop V who s=Some setup->SourceSchedulerTreeInstructionComplete.selected V setup=SourceSchedulerTreeInstructionComplete.selected V s.
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[next answer]|];[|discriminate].
 intro Call;injection Call as Setup;subst setup;reflexivity.
Qed.
Theorem remove hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerRawDeferredState.transaction V s=None->SourceSchedulerMutex.owner(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some who->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(next(SourceSchedulerTreeInstructionComplete.selected V s))).
Proof.
 intros Valid Only Idle Own.
 destruct(SourceSchedulerRawDeferredEntry.popped V hash base gate ds jobs s who Valid Idle Own)as[setup[Entry SetupValid]].
 destruct(SourceSchedulerDeferredEntryCalls.pop_view V who s setup Entry)as[Same Permit].
 assert(SetupOnly:SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V setup)).
 { unfold SourceDeferredTreeModifyOnly.Only;rewrite Same;exact Only. }
 destruct(SourceSchedulerDeferredEntryCalls.available V who hash base gate ds jobs s(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)Valid Only Idle)as[raw Call].
 rewrite<-Same in Call.
 destruct(SourceSchedulerTreeInstructionComplete.remove V who hash base gate ds jobs setup next raw SetupValid SetupOnly Permit Call)as[out[After Run]].
 rewrite(pop_selected s setup Entry)in Run.
 exists out;split;[exact After|eapply SourceSchedulerDeferredCallerExecution.more;[eapply SourceSchedulerDeferredCallerSteps.pop_setup;[exact Idle|exact Own|exact Entry]|exact Run]].
Qed.
Theorem acquired_insert hash base gate ds jobs s mutex kept records next:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerDeferredActions.sync V s mutex)(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros History Acquire Layout.
 pose proof(SourceSchedulerRawDeferredExecution.preserved V hash base gate ds jobs _ _ History(SourceSchedulerRawDeferredState.initialized V hash base gate ds jobs))as Valid.
 eapply insert.
 - eapply SourceSchedulerDeferredActions.acquired;[exact Valid|exact Acquire].
 - exact(SourceSchedulerDeferredEntryCalls.reachable V hash base gate ds jobs s History).
 - exact(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs s who mutex Valid Acquire).
 - exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ mutex Acquire).
 - exact Layout.
Qed.
Theorem acquired_remove hash base gate ds jobs s mutex next:
 SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)s->
 SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerDeferredActions.sync V s mutex)(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(next(SourceSchedulerTreeInstructionComplete.selected V s))).
Proof.
 intros History Acquire.
 pose proof(SourceSchedulerRawDeferredExecution.preserved V hash base gate ds jobs _ _ History(SourceSchedulerRawDeferredState.initialized V hash base gate ds jobs))as Valid.
 eapply(remove hash base gate ds jobs(SourceSchedulerDeferredActions.sync V s mutex)next).
 - eapply SourceSchedulerDeferredActions.acquired;[exact Valid|exact Acquire].
 - exact(SourceSchedulerDeferredEntryCalls.reachable V hash base gate ds jobs s History).
 - exact(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs s who mutex Valid Acquire).
 - exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ mutex Acquire).
Qed.
End Payload.
End SourceSchedulerLockedTreeCompletion.
Print Assumptions SourceSchedulerLockedTreeCompletion.acquired_insert.
Print Assumptions SourceSchedulerLockedTreeCompletion.acquired_remove.
