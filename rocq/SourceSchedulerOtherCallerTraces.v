(** Count, lock and tail callers emit their actual source events.
    None can invent a successful tree-removal result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceDeferredCallerEventReady
 SourceSchedulerCountReadCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller
 SourceSchedulerDeferredTailCaller.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerOtherCallerTraces.
Section Payload.
Context(V:Type)(who:nat).
Theorem read hash base gate ds jobs s out:
 SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out->forall ready,exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerCountReadCaller.view V s)events(SourceSchedulerCountReadCaller.view V out) /\ SourceDeferredCallerEventReady.Good ready events.
Proof.
 intro Run;destruct Run as[s next raw At Call|s next Actual Frame|s next Actual Frame|s next value At Reply];intro ready.
 - exists[];split;[unfold SourceSchedulerCountReadCaller.view;rewrite At;constructor|constructor].
 - exists[];split;constructor.
 - exists[];split;constructor.
 - exists[SourceDeferredCallerProgram.CountRead value];split.
   + unfold SourceSchedulerCountReadCaller.view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
   + constructor;[exact I|constructor].
Qed.
Theorem count hash base gate ds jobs s out:
 SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->forall ready,exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerCountModifyCaller.view V s)events(SourceSchedulerCountModifyCaller.view V out) /\ SourceDeferredCallerEventReady.Good ready events.
Proof.
 intro Run;destruct Run as[s op next raw At Permit Call|s next Actual Frame|s next Actual Frame|s op next At Reply];intro ready.
 - exists[];split;[unfold SourceSchedulerCountModifyCaller.view;rewrite At;constructor|constructor].
 - exists[];split;constructor.
 - exists[];split;constructor.
 - unfold SourceSchedulerCountModifyCaller.view;rewrite At;destruct op as[amount|].
   + exists[SourceDeferredCallerProgram.Added amount];split;[eapply SourceDeferredCallerProgram.more;[constructor|constructor]|constructor;[exact I|constructor]].
   + exists[SourceDeferredCallerProgram.Subtracted];split;[eapply SourceDeferredCallerProgram.more;[constructor|constructor]|constructor;[exact I|constructor]].
Qed.
Theorem lock hash base gate ds jobs s out:
 SourceSchedulerDeferredLockCaller.Step V who hash base gate ds jobs s out->forall ready,exists events,
 SourceDeferredCallerProgram.Runs(SourceSchedulerDeferredLockCaller.view V s)events(SourceSchedulerDeferredLockCaller.view V out) /\ SourceDeferredCallerEventReady.Good ready events.
Proof.
 intro Run;destruct Run as[s next mutex At Call|s next Actual Frame|s next mutex At Acquire];intro ready.
 - exists[];split;[unfold SourceSchedulerDeferredLockCaller.view;rewrite At;constructor|constructor].
 - exists[];split;constructor.
 - exists[SourceDeferredCallerProgram.Locked];split.
   + unfold SourceSchedulerDeferredLockCaller.view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
   + constructor;[exact I|constructor].
Qed.
Theorem tail s program event out next:SourceSchedulerDeferredTailCaller.Step V who s program event out next->forall ready,
 SourceDeferredCallerProgram.Runs program[event]next /\ SourceDeferredCallerEventReady.Good ready[event].
Proof.
 intro Run;destruct Run;intro ready;split;[eapply SourceDeferredCallerProgram.more;constructor|constructor;[exact I|constructor]|eapply SourceDeferredCallerProgram.more;constructor|constructor;[exact I|constructor]].
Qed.
End Payload.
End SourceSchedulerOtherCallerTraces.
Print Assumptions SourceSchedulerOtherCallerTraces.tail.
