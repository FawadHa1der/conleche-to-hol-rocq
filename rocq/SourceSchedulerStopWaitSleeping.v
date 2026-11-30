(** The selected worker's actual condition-variable registration agrees
    with its control phase, including notifications from other callers. *)
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerMutexCallerFrames
 SourceSchedulerIdleMutexFacts SourceSchedulerIdleMutexActions
 SourceSchedulerStopWaitProtocol SourceSchedulerStopWaitState SourceSchedulerStopWaitMutexExecution.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitSleeping.
Module S:=SourceSchedulerStopWaitState.
Module E:=SourceSchedulerStopWaitMutexExecution.
Module M:=SourceSchedulerMutex.
Module F:=SourceSchedulerIdleMutexFacts.
Module CF:=SourceSchedulerMutexCallerFrames.
Module C:=SourceSchedulerStopWaitProtocol.
Theorem wake_other s who out observer:M.wake who s=Some out->observer<>who->M.threads out observer=M.threads s observer.
Proof.
 unfold M.wake;destruct(M.threads s who);try discriminate;intros Run Different;injection Run as Equal;subst out.
 cbn[M.local M.threads];apply M.other;exact Different.
Qed.
Theorem notified s w phase:M.threads(M.notify_all s)w=M.Sleeping <-> E.notified phase=C.Sleeping.
Proof. cbn[M.notify_all M.threads];destruct(M.threads s w),phase;split;discriminate. Qed.
Theorem preserved w n s out:w<>n->E.Step w n s out->S.Resources s->S.SleepMatches w s->S.SleepMatches w out.
Proof.
 intros Different Run;destruct Run;intros[_[_ Valid]];unfold S.SleepMatches;
 cbn[S.next S.with_mutex S.mutex S.worker];intro Match.
 - rewrite(proj2(F.requested w _ _ H0)),H;split;discriminate.
 - rewrite(proj2(proj2(F.acquired w _ _ H0)));split;discriminate.
 - rewrite H in Match;split;intro Bad;try discriminate;apply Match in Bad;discriminate.
 - rewrite H in Match;split;intro Bad;try discriminate;apply Match in Bad;discriminate.
 - rewrite(proj2(F.sleeping w _ _ H0));split;reflexivity.
 - rewrite(proj2(proj2(F.acquired w _ _ H0)));split;discriminate.
 - rewrite(proj2(F.unlocked w _ _ H0));split;discriminate.
 - rewrite H in Match;split;intro Bad;try discriminate;apply Match in Bad;discriminate.
 - rewrite(CF.requested _ _ _ H0 w Different);exact Match.
 - rewrite(CF.acquired _ _ _ H0 w Different);exact Match.
 - rewrite(CF.unlocked _ _ _ H0 w Different);exact Match.
 - apply notified.
 - rewrite(CF.requested _ _ _ H1 w)by congruence;exact Match.
 - rewrite(CF.acquired _ _ _ H1 w)by congruence;exact Match.
 - rewrite(CF.unlocked _ _ _ H1 w)by congruence;exact Match.
 - rewrite(SourceSchedulerIdleMutexActions.waiting_other _ _ _ H1 w)by congruence;exact Match.
 - rewrite(proj2(proj2(M.awakened w _ _ Valid H0)));split;discriminate.
 - rewrite(wake_other _ _ _ w H0)by congruence;exact Match.
 - apply notified.
Qed.
End SourceSchedulerStopWaitSleeping.
Print Assumptions SourceSchedulerStopWaitSleeping.preserved.
