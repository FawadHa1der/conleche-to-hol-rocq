(** Arbitrarily interleaved composed queue callers preserve physical
    queue ownership and execute the literal source call sequence. These
    are completed-call safety results; worker/commit actor-loop placement
    and native primitive implementation remain separate boundaries. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerPreservation
 SourceDeferredCallerProgram SourceDeferredCallerTraceShapes SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution
 SourceSchedulerRoutedState SourceSchedulerRoutedQueue.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDeferredCallerExecution.
Section Payload.
Context(V:Type)(who:nat).
Inductive Runs hash base gate ds jobs:SourceSchedulerDeferredCallerState.State V->SourceSchedulerDeferredCallerState.State V->Prop:=
 |done:forall s,Runs hash base gate ds jobs s s
 |more:forall s mid out,SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs s mid->Runs hash base gate ds jobs mid out->Runs hash base gate ds jobs s out.
Lemma append hash base gate ds jobs s mid out:SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s mid->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs mid out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerRawDeferredExecution.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem history hash base gate ds jobs s out:Runs hash base gate ds jobs s out->SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs out /\ SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerDeferredCallerState.shared V s)(SourceSchedulerDeferredCallerState.shared V out) /\ exists events,SourceDeferredCallerProgram.Runs(SourceSchedulerDeferredCallerState.view V s)events(SourceSchedulerDeferredCallerState.view V out).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intro Before.
 - split;[exact Before|split;[constructor|exists[];constructor]].
 - pose proof(SourceSchedulerDeferredCallerPreservation.preserved V who hash base gate ds jobs s mid Before First)as Mid.
   destruct(IH Mid)as[After[Physical[events Program]]];split;[exact After|split].
   + eapply append;[exact(SourceSchedulerDeferredCallerPreservation.physical V who hash base gate ds jobs s mid Before First)|exact Physical].
   + destruct(SourceSchedulerDeferredCallerPreservation.program V who hash base gate ds jobs s mid Before First)as[prefix Prefix].
     exists(prefix++events);eapply SourceDeferredCallerProgram.append;[exact Prefix|exact Program].
Qed.
Theorem enqueue_completed hash base gate ds jobs s out records answer notices result:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->Runs hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.enqueue records answer notices))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result))->
 result=answer /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out /\
 SourceDeferredCallerProgram.Runs(SourceDeferredCallerProgram.enqueue records answer notices)([SourceDeferredCallerProgram.Locked;SourceDeferredCallerProgram.Inserted records;SourceDeferredCallerProgram.Added(length records);SourceDeferredCallerProgram.Unlocked]++repeat SourceDeferredCallerProgram.Notified notices)(SourceDeferredCallerProgram.Return result).
Proof.
 intros Before Run;destruct(history hash base gate ds jobs _ _ Run Before)as[After[Physical[events Program]]].
 destruct(SourceDeferredCallerTraceShapes.enqueue_exact records answer notices events result Program)as[Events Result].
 split;[exact Result|split;[exact After|split;[exact Physical|rewrite<-Events;exact Program]]].
Qed.
Theorem pop_completed hash base gate ds jobs s out result:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->Runs hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result))->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out /\ exists events,
 SourceDeferredCallerProgram.Runs SourceDeferredCallerProgram.pop events(SourceDeferredCallerProgram.Return result) /\ SourceDeferredCallerTraceShapes.PopTrace events result.
Proof.
 intros Before Run;destruct(history hash base gate ds jobs _ _ Run Before)as[After[Physical[events Program]]].
 split;[exact After|split;[exact Physical|exists events;split;[exact Program|apply SourceDeferredCallerTraceShapes.pop_exact;exact Program]]].
Qed.
Theorem unique_enqueues hash base gate ds jobs program out result:
 Runs hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)program)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result))->NoDup(SourceSchedulerRoutedState.queued V(SourceSchedulerRawDeferredState.routing V out)).
Proof.
 intro Run;destruct(history hash base gate ds jobs _ _ Run(SourceSchedulerDeferredCallerState.initialized V who hash base gate ds jobs program))as[After Rest].
 eapply SourceSchedulerRoutedQueue.enqueue_unique;exact(proj1 After).
Qed.
End Payload.
End SourceSchedulerDeferredCallerExecution.
Print Assumptions SourceSchedulerDeferredCallerExecution.enqueue_completed.
Print Assumptions SourceSchedulerDeferredCallerExecution.pop_completed.
Print Assumptions SourceSchedulerDeferredCallerExecution.unique_enqueues.
