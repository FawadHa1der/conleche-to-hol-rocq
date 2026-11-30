(** Actual reference execution preserves the shared resources and projects
    to either a control step or a stutter. No read value is an oracle. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerStopWaitState SourceSchedulerStopWaitProtocol SourceSchedulerStopWaitRefExecution SourceSchedulerStopWaitRefProjection.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitRefSound.
Module S:=SourceSchedulerStopWaitState.
Module E:=SourceSchedulerStopWaitRefExecution.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceSchedulerStopWaitProtocol.
Module R:=SourceSchedulerStopWaitRefProjection.
Theorem resources w n s out:E.Step w n s out->S.Resources s->S.Resources out.
Proof.
 intro Run;destruct Run;intros[Stop[[valueGood Count]Mutex]];
 unfold S.Resources;cbn[S.with_stop S.with_count S.stop S.count S.mutex S.flag].
 - split;[eapply H.invoke_valid;[exact Stop|exact H0]|split;[exists valueGood;exact Count|exact Mutex]].
 - split;[eapply H.invoke_valid;[exact Stop|exact H0]|split;[exists valueGood;exact Count|exact Mutex]].
 - destruct(P.refinement bool unit _ _ _ _ _ Stop H)as[next[Equal Good]];cbn[P.Observe]in Equal;subst next.
   split;[exact Good|split;[exists valueGood;exact Count|exact Mutex]].
 - split;[exact(proj2(R.read _ _ _ _ _ _ Stop H0))|split;[exists valueGood;exact Count|exact Mutex]].
 - split;[exact(proj2(R.read _ _ _ _ _ _ Stop H0))|split;[exists valueGood;exact Count|exact Mutex]].
 - split;[exact(proj2(R.store _ _ _ _ _ _ Stop H0))|split;[exists valueGood;exact Count|exact Mutex]].
 - split;[exact Stop|split;[exists valueGood;eapply H.invoke_valid;[exact Count|exact H0]|exact Mutex]].
 - split;[exact Stop|split;[exists valueGood;eapply H.invoke_valid;[exact Count|exact H0]|exact Mutex]].
 - destruct(P.refinement nat unit _ _ _ _ _ Count H)as[next[_ Good]].
   split;[exact Stop|split;[exists next;exact Good|exact Mutex]].
 - destruct(P.refinement nat unit _ _ _ _ _ Count H0)as[next[_ Good]].
   split;[exact Stop|split;[exists next;exact Good|exact Mutex]].
 - destruct(P.refinement nat unit _ _ _ _ _ Count H0)as[next[_ Good]].
   split;[exact Stop|split;[exists next;exact Good|exact Mutex]].
Qed.
Theorem projection w n s out:E.Step w n s out->S.Resources s->S.Edge(S.project w n s)(S.project w n out).
Proof.
 intro Run;destruct Run;intros[Stop Rest];try(left;reflexivity).
 - right;exists(C.WorkerStep false);exact(proj1(R.read_control false(S.project w n s)_ _ _ _ _ H Stop H0)).
 - right;exists C.NotifierStep;exact(proj1(R.store_control(S.project w n s)_ _ _ _ _ H Stop H0)).
 - right;exists(C.WorkerStep(value=?0));unfold C.tick;cbn[S.project C.worker];rewrite H;reflexivity.
Qed.
Theorem sleeping w n s out:E.Step w n s out->S.SleepMatches w s->S.SleepMatches w out.
Proof.
 intro Run;destruct Run;unfold S.SleepMatches;cbn[S.with_stop S.with_count S.worker S.mutex];intro Match;try exact Match.
 - rewrite H in Match;destruct value;split;intro Bad;try discriminate;apply Match in Bad;discriminate.
 - rewrite H in Match;destruct(value=?0);split;intro Bad;try discriminate;apply Match in Bad;discriminate.
Qed.
End SourceSchedulerStopWaitRefSound.
Print Assumptions SourceSchedulerStopWaitRefSound.resources.
Print Assumptions SourceSchedulerStopWaitRefSound.projection.
