(** Erasing the source control retains actual reference and mutex traces.
    Thus the handshake safety theorem is attached to executions of the
    shared primitives, including all environment calls, rather than merely
    to a finite transition certificate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceSchedulerMutex
 SourceSchedulerStopWaitState SourceSchedulerStopWaitRefExecution
 SourceSchedulerStopWaitMutexExecution SourceSchedulerStopWaitExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitPrimitiveTraces.
Module S:=SourceSchedulerStopWaitState.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module M:=SourceSchedulerMutex.
Module R:=SourceSchedulerStopWaitRefExecution.
Module L:=SourceSchedulerStopWaitMutexExecution.
Module E:=SourceSchedulerStopWaitExecution.
Definition Traces s out:=
 (exists events,H.Runs bool unit(S.stop s)events(S.stop out)) /\
 (exists events,H.Runs nat unit(S.count s)events(S.count out)) /\ M.Runs(S.mutex s)(S.mutex out).
Lemma reference_step V T s event out:H.Step V T s event out->exists events,H.Runs V T s events out.
Proof. intro Step;exists[event];eapply H.more;[exact Step|constructor]. Qed.
Theorem reference w n s out:R.Step w n s out->Traces s out.
Proof.
 intro Run;destruct Run;unfold Traces;cbn[S.with_stop S.with_count S.stop S.count S.mutex].
 all: split;[|split;[|constructor]].
 all: try(exists[];constructor).
 all: eapply reference_step.
 - eapply H.call;exact H0.
 - eapply H.call;exact H0.
 - eapply H.advance;exact H.
 - eapply H.advance;exact H0.
 - eapply H.advance;exact H0.
 - eapply H.advance;exact H0.
 - eapply H.call;exact H0.
 - eapply H.call;exact H0.
 - eapply H.advance;exact H.
 - eapply H.advance;exact H0.
 - eapply H.advance;exact H0.
Qed.
Theorem mutex w n s out:L.Step w n s out->Traces s out.
Proof.
 intro Run;pose proof(L.primitive _ _ _ _ Run)as Actual.
 assert(Trace:M.Runs(S.mutex s)(S.mutex out)).
 { destruct Actual as[Equal|Step];[rewrite Equal;constructor|eapply M.more;[exact Step|constructor]]. }
 destruct Run;unfold Traces; (split;[exists[];constructor|split;[exists[];constructor|exact Trace]]).
Qed.
Lemma reference_append V T s xs mid ys out:H.Runs V T s xs mid->H.Runs V T mid ys out->H.Runs V T s(xs++ys)out.
Proof. intro Run;induction Run as[s|s event mid events finish First Tail IH];intro Rest;[exact Rest|cbn;eapply H.more;[exact First|apply IH;exact Rest]]. Qed.
Lemma mutex_append s mid out:M.Runs s mid->M.Runs mid out->M.Runs s out.
Proof. intro Run;induction Run as[s|s mid finish First Tail IH];intro Rest;[exact Rest|eapply M.more;[exact First|apply IH;exact Rest]]. Qed.
Theorem history w n s out:E.Runs w n s out->Traces s out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH].
 - split;[exists[];constructor|split;[exists[];constructor|constructor]].
 - assert(One:Traces s mid)by(destruct First;[eapply reference;eassumption|eapply mutex;eassumption]).
   destruct One as[[stop1 Stop1][[count1 Count1]Mutex1]];destruct IH as[[stop2 Stop2][[count2 Count2]Mutex2]].
   split;[exists(stop1++stop2);eapply reference_append;eassumption|].
   split;[exists(count1++count2);eapply reference_append;eassumption|eapply mutex_append;eassumption].
Qed.
End SourceSchedulerStopWaitPrimitiveTraces.
Print Assumptions SourceSchedulerStopWaitPrimitiveTraces.history.
