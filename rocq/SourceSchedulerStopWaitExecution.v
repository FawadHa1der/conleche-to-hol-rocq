(** The interleaved concrete stop/wait execution has no sleeping selected
    worker after its stop notifier finishes, even in later states. Reads
    and stores are actual reference events; lock, wait and wake are actual
    value-level primitive calls. This safety result makes no fairness or
    native runtime claim. Whole worker-program placement remains separate. *)
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerStopWaitProtocol
 SourceSchedulerStopWaitState SourceSchedulerStopWaitRefExecution SourceSchedulerStopWaitRefSound
 SourceSchedulerStopWaitMutexExecution SourceSchedulerStopWaitMutexSound SourceSchedulerStopWaitSleeping.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitExecution.
Module S:=SourceSchedulerStopWaitState.
Module M:=SourceSchedulerMutex.
Module C:=SourceSchedulerStopWaitProtocol.
Module R:=SourceSchedulerStopWaitRefExecution.
Module RS:=SourceSchedulerStopWaitRefSound.
Module L:=SourceSchedulerStopWaitMutexExecution.
Module LS:=SourceSchedulerStopWaitMutexSound.
Inductive Step(w n:nat):S.State->S.State->Prop:=
 |reference:forall s out,R.Step w n s out->Step w n s out
 |mutex:forall s out,L.Step w n s out->Step w n s out.
Inductive Runs(w n:nat):S.State->S.State->Prop:=
 |done:forall s,Runs w n s s
 |more:forall s mid out,Step w n s mid->Runs w n mid out->Runs w n s out.
Definition Valid w n s:=S.Resources s /\ S.SleepMatches w s /\ C.good(S.project w n s)=true.
Theorem one w n s out:w<>n->Step w n s out->Valid w n s->Valid w n out.
Proof.
 intros Different Run[Resources[Sleeping Control]];destruct Run;unfold Valid.
 - split;[eapply RS.resources;eassumption|split;[eapply RS.sleeping;eassumption|]].
   eapply S.edge_good;[eapply RS.projection;eassumption|exact Control].
 - split;[eapply L.resources;eassumption|split;[eapply SourceSchedulerStopWaitSleeping.preserved;eassumption|]].
   eapply S.edge_good;[eapply LS.projection;eassumption|exact Control].
Qed.
Theorem history w n s out:w<>n->Runs w n s out->Valid w n s->Valid w n out.
Proof. intros Different Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized w n value out:w<>n->Runs w n(S.initial value)out->Valid w n out.
Proof.
 intros Different Run;eapply history;[exact Different|exact Run|].
 split;[apply S.initialized|split;[apply S.initial_sleep|reflexivity]].
Qed.
Theorem no_lost_wakeup w n value out:w<>n->Runs w n(S.initial value)out->
 S.notifier out=C.Finished->M.threads(S.mutex out)w<>M.Sleeping.
Proof.
 intros Different Run Finished Sleeping;destruct(initialized _ _ _ _ Different Run)as[Resources[Matches Good]].
 apply Matches in Sleeping;exact(C.no_lost_wakeup(S.project w n out)Good Finished Sleeping).
Qed.
End SourceSchedulerStopWaitExecution.
Print Assumptions SourceSchedulerStopWaitExecution.no_lost_wakeup.
