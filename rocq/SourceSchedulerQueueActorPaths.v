(** Finite selected-command paths and their exact private-control effects.
    These helpers only assemble already defined simultaneous execution steps. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerDeferredCallerState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPaths.
Section Payload.
Context(V:Type).
Theorem selected who s out:SourceSchedulerQueueActorState.actors V(SourceSchedulerQueueActorState.select V who s out)who=SourceSchedulerQueueActorState.local V out.
Proof. unfold SourceSchedulerQueueActorState.select;cbn[SourceSchedulerQueueActorState.actors];rewrite Nat.eqb_refl;reflexivity. Qed.
Theorem other who s out observer:observer<>who->SourceSchedulerQueueActorState.actors V(SourceSchedulerQueueActorState.select V who s out)observer=SourceSchedulerQueueActorState.actors V s observer.
Proof. intro Different;unfold SourceSchedulerQueueActorState.select;cbn[SourceSchedulerQueueActorState.actors];apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Theorem append hash base gate ds jobs s mid out:
 SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s mid->SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs mid out->SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerQueueActorExecution.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem single hash base gate ds jobs s who out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who s)out->SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s(SourceSchedulerQueueActorState.select V who s out).
Proof. intro Run;eapply SourceSchedulerQueueActorExecution.more;[apply SourceSchedulerQueueActorExecution.command;exact Run|constructor]. Qed.
End Payload.
End SourceSchedulerQueueActorPaths.
Print Assumptions SourceSchedulerQueueActorPaths.append.
